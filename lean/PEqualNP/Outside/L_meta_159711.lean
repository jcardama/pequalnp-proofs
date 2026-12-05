import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159711 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148952220660791287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [6, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
