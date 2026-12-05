import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163949 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428941609300181184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [7, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
