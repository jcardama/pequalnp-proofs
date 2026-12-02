import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_gct_165 : (∀ (d q : ℕ) (l : Fin d → Fin 3 × Fin q → ℂ), (∀ (ε : ℂ) (u : Fin d → ℂ), ∑ j, (ε + ∑ k, u k * l k (0, j)) * (ε + ∑ k, u k * l k (1, j)) * (ε + ∑ k, u k * l k (2, j)) = (q : ℂ) * ε ^ 3) → ∀ (S : Type) [CommRing S] [Algebra ℂ S] (ε : S) (u : Fin d → S), ∑ j, (ε + ∑ k, algebraMap ℂ S (l k (0, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (1, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (2, j)) * u k) = (q : S) * ε ^ 3) := by
  intro d q l h S _ _ ε u
  let e : MvPolynomial (Option (Fin d)) ℂ := MvPolynomial.X none
  let f (i : Fin 3) (j : Fin q) :=
    e + ∑ k, MvPolynomial.C (l k (i, j)) * MvPolynomial.X (some k)
  have hp : (∑ j, f 0 j * f 1 j * f 2 j) = (q : MvPolynomial (Option (Fin d)) ℂ) * e ^ 3 := by
    apply MvPolynomial.funext
    intro x
    simp only [f, e, map_sum, map_add, map_mul, map_pow, map_natCast,
      MvPolynomial.eval_X, MvPolynomial.eval_C]
    simpa only [mul_comm] using h (x none) (fun k => x (some k))
  let x : Option (Fin d) → S := fun o => o.elim ε u
  have hs := congrArg (MvPolynomial.aeval x : MvPolynomial (Option (Fin d)) ℂ →ₐ[ℂ] S) hp
  simpa only [f, e, map_sum, map_add, map_mul, map_pow, map_natCast,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C, x, Option.elim] using hs
