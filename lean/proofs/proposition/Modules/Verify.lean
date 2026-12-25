import Span
namespace PrimeSpan

def trial (n : ℕ) : Bool :=
  decide (2 ≤ n) && ((List.range (Nat.sqrt n - 1)).all fun i => decide (¬ i+2 ∣ n))

theorem trial_iff (n : ℕ) : trial n = true ↔ n.Prime := by
  rw [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨hn,fun m l u => ?_⟩
    have e := of_decide_eq_true (h (m-2) (List.mem_range.mpr (by omega)))
    rwa [show m-2+2=m by omega] at e
  · rintro ⟨hn,h⟩
    refine ⟨hn,fun i hi => decide_eq_true (h _ (by omega) ?_)⟩
    rw [List.mem_range] at hi
    omega

local instance fastPrime (n : ℕ) : Decidable n.Prime :=
  decidable_of_iff (trial n = true) (trial_iff n)

def gap (a b : ℕ) : Bool :=
  (List.range (b-a-1)).all fun i => decide (¬ (a+i+1).Prime)

lemma empty {a b : ℕ} (h : gap a b = true) (m : ℕ) (l : a < m) (u : m < b) : ¬ m.Prime := by
  have e := of_decide_eq_true (List.all_eq_true.mp h (m-a-1) (List.mem_range.mpr (by omega)))
  rwa [show a+(m-a-1)+1=m by omega] at e

def triple (q p r : ℕ) : Bool :=
  decide (q.Prime ∧ r.Prime ∧ q < p ∧ p < r) && gap q p && gap p r &&
    (if p ∈ rocSpanList then decide (27183^(r-q) < p^2 * 10000^(r-q))
     else decide (p^2 * 10000^(r-q) ≤ 27182^(r-q)))

def check (p q r : ℕ) : Bool :=
  if p.Prime ∧ 2 < p then triple q p r else decide (p ∉ rocSpanList)

theorem valid (p q r : ℕ) (h : check p q r = true) : p ∈ rocSpanList ↔ rocShortSpan p := by
  unfold check at h
  split at h
  next hp =>
    have hj := h
    simp only [triple,Bool.and_eq_true,decide_eq_true_eq] at hj
    rcases hj with ⟨⟨⟨⟨hq,hr,l,u⟩,g⟩,f⟩,e⟩
    have t : rocSpanTriple q p r := ⟨hq,hp.1,hr,l,u,empty g,empty f⟩
    have a := expSpan p q r hp.1.pos (by omega)
    constructor
    · intro m
      rw [ite_eq_left m] at e
      exact ⟨q,r,t,a.mpr (yes _ _ (of_decide_eq_true e))⟩
    · rintro ⟨x,y,w,s⟩
      obtain ⟨rfl,rfl⟩ := unique q p r x y t w
      by_contra m
      rw [ite_eq_right m] at e
      exact no _ _ (of_decide_eq_true e) (a.mp s)
  next hp =>
    constructor
    · exact fun m => False.elim (of_decide_eq_true h m)
    · rintro ⟨q,r,⟨hq,hm,_,l,_⟩,_⟩
      exact False.elim (hp ⟨hm,lt_of_le_of_lt hq.two_le l⟩)
end PrimeSpan
