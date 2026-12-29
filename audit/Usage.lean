import EMB
/-! Which declarations does `EMB.principal_result` actually depend on? -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modOf (c : Name) : Option Name := do
    let i ← env.getModuleIdxFor? c
    let m := env.header.moduleNames[i.toNat]!
    if m.getRoot == `EMB then some m else none
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[`EMB.principal_result]
  while todo.size > 0 do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    if (modOf c).isNone then continue
    seen := seen.insert c
    if let some ci := env.find? c then
      for d in ci.getUsedConstantsAsSet.toList do
        unless seen.contains d do todo := todo.push d
      if let .inductInfo ii := ci then
        for d in ii.ctors do todo := todo.push d
  for m in env.header.moduleNames do
    unless m.getRoot == `EMB do continue
    let mut tot := 0; let mut use := 0; let mut lt := 0; let mut lu := 0
    let mut unused : Array Name := #[]
    for (c, _) in env.constants.map₁.toList do
      if modOf c != some m then continue
      if c.isInternalDetail then continue
      let some r ← findDeclarationRanges? c | continue
      -- skip projections, constructors and other names generated from a parent
      if let some rp ← findDeclarationRanges? c.getPrefix then
        if rp.range.pos.line ≤ r.range.pos.line && r.range.endPos.line ≤ rp.range.endPos.line then continue
      let n := r.range.endPos.line - r.range.pos.line + 1
      tot := tot + 1; lt := lt + n
      if seen.contains c then use := use + 1; lu := lu + n
      else unused := unused.push c
    if tot > 0 then
      logInfo m!"USAGE {m} decls {use}/{tot} lines {lu}/{lt}"
      if unused.size > 0 then logInfo m!"UNUSED {m} {unused.toList.take 400}"
