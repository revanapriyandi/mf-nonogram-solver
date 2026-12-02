import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'

function parse(text) {
  const lines = text.trim().split('\n')
  const [W, H] = lines[0].split(' ').map(Number)
  const clue = (s) => (s.trim() === '0' ? [] : s.trim().split(' ').map(Number))
  return { W, H, rows: lines.slice(1, 1 + H).map(clue), cols: lines.slice(1 + H, 1 + H + W).map(clue) }
}

function encode(puz) {
  const { W, H, rows, cols } = puz
  const clauses = []
  const choice = []
  let nvars = W * H
  const cell = (y, x) => y * W + x + 1
  function addLine(clue, L, pos) {
    const K = clue.length
    const starts = []
    let pre = 0
    for (let j = 0; j < K; j++) {
      const len = clue[j]
      let after = 0
      for (let t = j + 1; t < K; t++) after += clue[t] + 1
      const hi = L - len - after
      const opts = []
      for (let s = pre; s <= hi; s++) {
        opts.push({ s, v: ++nvars })
        choice.push(nvars)
      }
      starts.push(opts)
      if (!opts.length) clauses.push([])
      else clauses.push(opts.map((o) => o.v))
      let prev = 0
      for (const o of opts) {
        if (prev) {
          const aux = ++nvars
          clauses.push([-o.v, aux])
          clauses.push([-prev, aux])
          clauses.push([-o.v, -prev])
          prev = aux
        } else {
          const aux = ++nvars
          clauses.push([-o.v, aux])
          prev = aux
        }
      }
      pre += len + 1
    }
    const pref = []
    for (const opts of starts) {
      if (!opts.length) {
        pref.push([])
        continue
      }
      const qs = []
      for (let t = 0; t < opts.length; t++) qs.push(++nvars)
      const last = opts.length - 1
      clauses.push([-qs[last], opts[last].v], [-opts[last].v, qs[last]])
      for (let t = 0; t < last; t++) {
        clauses.push([-qs[t], opts[t].v, qs[t + 1]])
        clauses.push([-opts[t].v, qs[t]])
        clauses.push([-qs[t + 1], qs[t]])
      }
      pref.push(qs)
    }
    for (let j = 0; j + 1 < K; j++) {
      const len = clue[j]
      const qs = pref[j + 1]
      const nopts = starts[j + 1]
      for (const a of starts[j]) {
        const need = a.s + len + 1
        let t = 0
        while (t < nopts.length && nopts[t].s < need) t++
        if (t >= nopts.length) clauses.push([-a.v])
        else clauses.push([-a.v, qs[t]])
      }
    }
    for (let i = 0; i < L; i++) {
      const cov = []
      for (let j = 0; j < K; j++) {
        const len = clue[j]
        for (const o of starts[j]) if (i >= o.s && i < o.s + len) cov.push(o.v)
      }
      const x = pos(i)
      if (!cov.length) clauses.push([-x])
      else {
        clauses.push([-x, ...cov])
        for (const c of cov) clauses.push([-c, x])
      }
    }
  }
  for (let x = 0; x < W; x++) addLine(cols[x], H, (i) => cell(i, x))
  for (let y = 0; y < H; y++) addLine(rows[y], W, (i) => cell(y, i))
  return { clauses, nvars, W, H, cell, choice }
}

function solve(enc, limit) {
  const { clauses, nvars, W, H, cell, choice } = enc
  const can = new Uint8Array(nvars + 1)
  for (let i = 1; i <= W * H; i++) can[i] = 1
  for (const v of choice) can[v] = 1
  const watch = Array.from({ length: nvars * 2 + 2 }, () => [])
  const bins = Array.from({ length: nvars * 2 + 2 }, () => [])
  const wid = (l) => (l > 0 ? l * 2 : -l * 2 + 1)
  function watchClause(c) {
    if (!c.length) return false
    if (c.length === 2) {
      bins[wid(c[0])].push(c)
      bins[wid(c[1])].push(c)
      return true
    }
    watch[wid(c[0])].push(c)
    if (c.length > 1) watch[wid(c[1])].push(c)
    return true
  }
  for (let i = 0; i < clauses.length; i++) clauses[i] = Int32Array.from(clauses[i])
  for (const c of clauses) {
    if (!c.length) return { ok: false }
    watchClause(c)
  }
  const val = new Int8Array(nvars + 1)
  const reason = new Array(nvars + 1)
  const lvl = new Int16Array(nvars + 1)
  const trail = []
  let head = 0
  let dl = 0
  let conflicts = 0
  const act = new Float64Array(nvars + 1)
  const phase = new Int8Array(nvars + 1).fill(1)
  for (const c of clauses) for (const lit of c) act[lit < 0 ? -lit : lit]++
  let actInc = 1
  const hp = []
  const hpos = new Int32Array(nvars + 1).fill(-1)
  function hup(i) {
    const v = hp[i]
    const a = act[v]
    while (i) {
      const p = (i - 1) >> 1
      if (act[hp[p]] >= a) break
      hp[i] = hp[p]
      hpos[hp[i]] = i
      i = p
    }
    hp[i] = v
    hpos[v] = i
  }
  function hdown(i) {
    const v = hp[i]
    const a = act[v]
    for (;;) {
      let c = i * 2 + 1
      if (c >= hp.length) break
      if (c + 1 < hp.length && act[hp[c + 1]] > act[hp[c]]) c++
      if (a >= act[hp[c]]) break
      hp[i] = hp[c]
      hpos[hp[i]] = i
      i = c
    }
    hp[i] = v
    hpos[v] = i
  }
  function hpush(v) {
    const i = hpos[v]
    if (i >= 0) {
      hup(i)
      return
    }
    hpos[v] = hp.length
    hp.push(v)
    hup(hpos[v])
  }
  function hpop() {
    const v = hp[0]
    const last = hp.pop()
    hpos[v] = -1
    if (v !== last) {
      hp[0] = last
      hpos[last] = 0
      hdown(0)
    }
    return v
  }
  for (let i = 1; i <= nvars; i++) if (can[i]) hpush(i)
  const seen = new Uint32Array(nvars + 1)
  let stamp = 1

  function assign(lit, why) {
    const v = lit < 0 ? -lit : lit
    const s = lit < 0 ? -1 : 1
    if (val[v] === s) return true
    if (val[v] === -s) return false
    val[v] = s
    reason[v] = why
    lvl[v] = dl
    trail.push(lit)
    return true
  }
  function propagate() {
    while (head < trail.length) {
      const lit = trail[head++]
      const bs = bins[wid(-lit)]
      for (let j = 0; j < bs.length; j++) {
        const c = bs[j]
        const other = c[0] === -lit ? c[1] : c[0]
        if (!assign(other, c)) return c
      }
      const ws = watch[wid(-lit)]
      let i = 0
      while (i < ws.length) {
        const c = ws[i]
        if (c.length === 1) {
          if (!assign(c[0], c)) return c
          i++
          continue
        }
        if (c[0] === -lit) {
          const t = c[0]
          c[0] = c[1]
          c[1] = t
        }
        const other = c[0]
        const ov = other < 0 ? -other : other
        if (val[ov] === (other < 0 ? -1 : 1)) {
          i++
          continue
        }
        let moved = false
        for (let k = 2; k < c.length; k++) {
          const l2 = c[k]
          const v2 = l2 < 0 ? -l2 : l2
          // not false
          if (val[v2] !== (l2 < 0 ? 1 : -1)) {
            c[1] = l2
            c[k] = -lit
            watch[wid(l2)].push(c)
            ws[i] = ws[ws.length - 1]
            ws.pop()
            moved = true
            break
          }
        }
        if (moved) continue
        if (!assign(other, c)) return c
        i++
      }
    }
    return null
  }
  function undo(to) {
    while (trail.length > to) {
      const l = trail.pop()
      const v = l < 0 ? -l : l
      phase[v] = val[v]
      val[v] = 0
      reason[v] = null
      if (can[v]) hpush(v)
    }
    head = trail.length
  }
  function analyze(conflict) {
    if (++stamp === 0xffffffff) {
      seen.fill(0)
      stamp = 1
    }
    const learnt = []
    let path = 0
    let p = 0
    let idx = trail.length - 1
    let clause = conflict
    for (;;) {
      for (const lit of clause) {
        if (p && lit === p) continue
        const v = lit < 0 ? -lit : lit
        if (seen[v] === stamp || !lvl[v]) continue
        seen[v] = stamp
        act[v] += actInc
        if (hpos[v] >= 0) hup(hpos[v])
        if (lvl[v] === dl) path++
        else learnt.push(lit)
      }
      while (seen[trail[idx] < 0 ? -trail[idx] : trail[idx]] !== stamp) idx--
      p = trail[idx--]
      path--
      if (!path) break
      clause = reason[p < 0 ? -p : p]
    }
    learnt.unshift(-p)
    let back = 0
    if (learnt.length > 1) {
      let m = 1
      for (let i = 2; i < learnt.length; i++) if (lvl[learnt[i] < 0 ? -learnt[i] : learnt[i]] > lvl[learnt[m] < 0 ? -learnt[m] : learnt[m]]) m = i
      const t = learnt[1]
      learnt[1] = learnt[m]
      learnt[m] = t
      back = lvl[learnt[1] < 0 ? -learnt[1] : learnt[1]]
    }
    return { learnt, back }
  }
  function pick() {
    while (hp.length && val[hp[0]]) hpop()
    return hp.length ? hp[0] : 0
  }
  for (const c of clauses) if (c.length === 1 && !assign(c[0], c)) return { ok: false, conflicts: 0 }
  if (propagate()) return { ok: false, conflicts: 0, root: true }
  const t0 = performance.now()
  let nextRestart = 1e12
  while (conflicts < limit) {
    if (conflicts >= nextRestart) {
      undo(0)
      dl = 0
      for (const c of clauses) if (c.length === 1 && !assign(c[0], c)) return { ok: false, conflicts, ms: performance.now() - t0 }
      if (propagate()) return { ok: false, conflicts, ms: performance.now() - t0, root: true }
      nextRestart = (nextRestart * 1.4) | 0
    }
    const v = pick()
    if (!v) return { ok: true, conflicts, ms: performance.now() - t0, val }
    dl++
    assign(phase[v] < 0 ? -v : v, null)
    for (;;) {
      const confl = propagate()
      if (!confl) break
      conflicts++
      if (!dl) return { ok: false, conflicts, ms: performance.now() - t0 }
      const { learnt, back } = analyze(confl)
      let keep = trail.length
      while (keep > 0) {
        const l = trail[keep - 1]
        const vv = l < 0 ? -l : l
        if (lvl[vv] <= back) break
        keep--
      }
      undo(keep)
      dl = back
      const lc = Int32Array.from(learnt)
      clauses.push(lc)
      watchClause(lc)
      if (!assign(learnt[0], learnt)) return { ok: false, conflicts, ms: performance.now() - t0, assign: true }
    }
    actInc *= 1.05
    if (actInc > 1e50) {
      for (let i = 1; i < act.length; i++) act[i] *= 1e-50
      actInc *= 1e-50
    }
  }
  return { ok: false, conflicts, ms: performance.now() - t0, val }
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input'
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output'
for (const id of readdirSync(I).sort()) {
  const p = parse(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'))
  const n = p.W * p.H
  const limit = n < 1500 ? 4000 : n < 2800 ? 30000 : 8000
  const r = solve(encode(p), limit)
  const lines = []
  for (let y = 0; y < p.H; y++) {
    let s = ''
    for (let x = 0; x < p.W; x++) s += r.val && r.val[y * p.W + x + 1] === 1 ? '#' : '.'
    lines.push(s)
  }
  mkdirSync(join(O, id), { recursive: true })
  writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n')
}
