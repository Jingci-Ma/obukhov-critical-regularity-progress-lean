import Lean
import Obukhov

open Lean

-- Core results of R003. Double-backtick names must resolve when this file is elaborated.
run_cmd do
  let required := #[``Obukhov.physicalTraceTail_antitone,
    ``Obukhov.physicalTraceTail_proper_eq,
    ``Obukhov.proper_physical_tail_le_terminal_thermal,
    ``Obukhov.effective_unit_hit_thermal_tail,
    ``Obukhov.terminal_thermal_tail_two_sided,
    ``Obukhov.terminal_thermal_tail_relative_tightness,
    ``Obukhov.physical_tail_boosted_backward_envelope,
    ``Obukhov.effective_unit_hit_boosted_terminal_clock,
    ``Obukhov.physical_tail_terminal_prefix_envelope,
    ``Obukhov.effective_unit_hit_requires_terminal_prefix_rate]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut checked := #[]
  for (modName, modData) in env.header.moduleNames.zip env.header.moduleData do
    if modName == `Obukhov.TerminalThermalClock then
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
