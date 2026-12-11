import Lean
import Obukhov

open Lean

-- Core results of R003. Double-backtick names must resolve when this file is elaborated.
run_cmd do
  let required := #[``Obukhov.frozenTailEnergy_le_exposure_closed,
    ``Obukhov.frozenTailEnergy_le_later_positive_exposure,
    ``Obukhov.frozenTailEnergy_le_terminal_positive_return,
    ``Obukhov.extend_of_cofinal_terminal_return_budget,
    ``Obukhov.extend_of_cofinal_quiet_terminal_cuts,
    ``Obukhov.effective_return_before_terminal_of_hot_suffix,
    ``Obukhov.nonextendible_cold_terminal_cut_round_trip]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut checked := #[]
  for (modName, modData) in env.header.moduleNames.zip env.header.moduleData do
    if [`Obukhov.FrozenAhead, `Obukhov.TerminalReturnBudget].contains modName then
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
