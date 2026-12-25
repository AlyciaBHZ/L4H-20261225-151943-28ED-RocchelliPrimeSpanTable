import Target
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
namespace SpanTable
theorem criterion {q p r : ℕ} (t : rocSpanTriple q p r) :
    (r:ℝ)-q < 2*Real.log p ↔ Real.exp 1 ^ (r-q) < (p:ℝ)^2 := by
  have lt : q ≤ r := (t.2.2.2.1.trans t.2.2.2.2.1).le
  have pos : (0:ℝ)<p := by exact_mod_cast t.2.1.pos
  rw [← Real.exp_lt_exp, ← Nat.cast_sub lt,
    show (2:ℝ)*Real.log p = Real.log p + Real.log p by ring,
    Real.exp_add, Real.exp_log pos, sq (p:ℝ), ← Real.exp_nat_mul, mul_one]

theorem yes {p n : ℕ} (h : 271829^n < p^2 * 100000^n) :
    Real.exp 1 ^ n < (p:ℝ)^2 := by
  have u : Real.exp 1 ≤ 271829/100000 := by linarith [Real.exp_one_lt_d9]
  apply lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le u n)
  rw [div_pow, div_lt_iff₀ (by positivity)]
  exact_mod_cast h

theorem no {p n : ℕ} (h : p^2 * 100000^n ≤ 271828^n) :
    (p:ℝ)^2 ≤ Real.exp 1 ^ n := by
  have u : (271828:ℝ)/100000 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) u n)
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem unique {q p r x y : ℕ} (h : rocSpanTriple q p r) (g : rocSpanTriple x p y) :
    q=x ∧ r=y := by
  obtain ⟨a,_,c,d,e,f,i⟩ := h
  obtain ⟨j,_,k,l,m,n,o⟩ := g
  constructor
  · exact le_antisymm (le_of_not_gt fun u => n q u d a) (le_of_not_gt fun u => f x u l j)
  · exact le_antisymm (le_of_not_gt fun u => i y m u k) (le_of_not_gt fun u => o r e u c)
end SpanTable
