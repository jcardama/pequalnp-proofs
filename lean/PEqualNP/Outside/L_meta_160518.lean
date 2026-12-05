import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160518 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13815847094918560699 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.not, [2]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [6, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
