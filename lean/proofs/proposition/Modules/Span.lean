import Target
import Mathlib

namespace PrimeSpan

lemma expSpan (p q r : ℕ) (hp : 0 < p) (h : q ≤ r) :
    (r : ℝ) - q < 2 * Real.log p ↔ Real.exp 1 ^ (r-q) < (p : ℝ)^2 := by
  rw [← Real.exp_lt_exp, ← Nat.cast_sub h, ← mul_one ((↑(r-q : ℕ)) : ℝ),
    Real.exp_nat_mul, show (2:ℝ) = ↑(2:ℕ) by norm_num, Real.exp_nat_mul,
    Real.exp_log (by exact_mod_cast hp)]

lemma yes (p d : ℕ) (h : 27183^d < p^2 * 10000^d) :
    Real.exp 1 ^ d < (p:ℝ)^2 := by
  have e : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  refine lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le e d) ?_
  rw [div_pow, div_lt_iff₀ (by positivity)]
  exact_mod_cast h

lemma no (p d : ℕ) (h : p^2 * 10000^d ≤ 27182^d) :
    ¬ Real.exp 1 ^ d < (p:ℝ)^2 := by
  have e : (27182:ℝ) / 10000 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  apply not_lt.mpr
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) e d)
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact_mod_cast h

lemma unique (q p r a b : ℕ) (h : rocSpanTriple q p r) (g : rocSpanTriple a p b) :
    q = a ∧ r = b := by
  rcases h with ⟨hq,_,hr,hqp,hpr,hl,hu⟩
  rcases g with ⟨ha,_,hb,hap,hpb,gl,gu⟩
  exact ⟨le_antisymm (le_of_not_gt fun e => gl q e hqp hq)
    (le_of_not_gt fun e => hl a e hap ha),
    le_antisymm (le_of_not_gt fun e => hu b hpb e hb)
    (le_of_not_gt fun e => gu r hpr e hr)⟩
end PrimeSpan
