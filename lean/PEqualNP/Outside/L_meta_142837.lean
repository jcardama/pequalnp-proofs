import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142837 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578661997496726387 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.not, [0]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
