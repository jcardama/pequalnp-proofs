import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_149

private lemma digitSum_step (x : ℕ) :
    (Nat.digits 2 x).sum = x % 2 + (Nat.digits 2 (x / 2)).sum := by
  cases x with
  | zero => simp
  | succ x => rw [Nat.digits_def' (by decide : 1 < 2) (Nat.succ_pos x), List.sum_cons]

private lemma digitSum_succ_le (x : ℕ) :
    (Nat.digits 2 (x + 1)).sum ≤ (Nat.digits 2 x).sum + 1 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [digitSum_step (x + 1), digitSum_step x]
    by_cases hx : x % 2 = 0
    · have hdiv : (x + 1) / 2 = x / 2 := by omega
      have hmod : (x + 1) % 2 = 1 := by omega
      rw [hdiv, hmod, hx]
      omega
    · have hdiv : (x + 1) / 2 = x / 2 + 1 := by omega
      have hmod : (x + 1) % 2 = 0 := by omega
      have h := ih (x / 2) (by omega)
      rw [hdiv, hmod]
      omega

private lemma digitSum_add_le (x a : ℕ) :
    (Nat.digits 2 (x + a)).sum ≤ (Nat.digits 2 x).sum + a := by
  induction a with
  | zero => simp
  | succ a ih =>
    exact (digitSum_succ_le (x + a)).trans (Nat.add_le_add_right ih 1)

private lemma digitSum_double (x : ℕ) : (Nat.digits 2 (x * 2)).sum = (Nat.digits 2 x).sum := by
  rw [digitSum_step (x * 2), show x * 2 % 2 = 0 by omega, show x * 2 / 2 = x by omega, zero_add]

lemma digitSum_weighted_le (n : ℕ) (α : Fin n → ℕ) :
    (Nat.digits 2 (∑ j, α j * 2 ^ (j : ℕ))).sum ≤ ∑ j, α j := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ,
      ← mul_assoc, ← Finset.sum_mul]
    rw [Nat.add_comm (α 0)]
    apply (digitSum_add_le _ _).trans
    rw [digitSum_double, Nat.add_comm _ (α 0)]
    exact Nat.add_le_add_left (ih fun j => α j.succ) _

end PEqualNP.Outside.L_gct_149

theorem PEqualNP.Outside.L_gct_149 : (∀ (n : ℕ) (α : Fin n → ℕ), (Nat.digits 2 (∑ j, α j * 2 ^ (j : ℕ))).sum ≤ ∑ j, α j ∧ 2 * ∑ j, α j * 2 ^ (j : ℕ) ≤ (∑ j, α j) * 2 ^ n) := by
  intro n α
  refine ⟨PEqualNP.Outside.L_gct_149.digitSum_weighted_le n α, ?_⟩
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  calc
    2 * (α j * 2 ^ (j : ℕ)) = α j * 2 ^ ((j : ℕ) + 1) := by rw [pow_succ]; ac_rfl
    _ ≤ α j * 2 ^ n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt j.isLt))
