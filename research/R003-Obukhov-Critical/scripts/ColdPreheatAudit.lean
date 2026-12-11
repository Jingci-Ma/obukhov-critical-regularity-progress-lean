import Lean
import Obukhov

open Lean

-- Core results of R003. Double-backtick names must resolve when this file is elaborated.
run_cmd do
  let required := #[``Obukhov.normalized_suffix_angular_lower,
    ``Obukhov.terminal_effective_angular_band,
    ``Obukhov.nonextendible_effective_front_nearly_undepleted,
    ``Obukhov.effective_excess_finds_hot_driver,
    ``Obukhov.nonextendible_disjoint_cold_preheat_chain]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut checked := #[]
  for (modName, modData) in env.header.moduleNames.zip env.header.moduleData do
    if [`Obukhov.AngularFrontWindow, `Obukhov.ColdPreheatChain].contains modName then
      -- Module ownership includes private and generated declarations, even if
      -- they have names outside the public Obukhov namespace.
      for decl in modData.constants do
        if let .axiomInfo _ := decl then
          throwError "Project axiom {decl.name}"
        let deps ← collectAxioms decl.name
        let extra := deps.filter fun ax => !allowed.contains ax
        unless extra.isEmpty do
          throwError "{decl.name} depends on disallowed axioms {extra.toList}"
        if let .thmInfo _ := decl then
          checked := checked.push decl.name
          logInfo m!"{decl.name} depends on {deps.toList}"
  for name in required do
    unless checked.contains name do
      throwError "Required theorem missing from audit: {name}"
  logInfo m!"Axiom audit passed for {checked.size} theorem declarations."
