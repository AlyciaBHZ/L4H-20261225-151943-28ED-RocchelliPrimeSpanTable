import Compare
import Table
namespace SpanTable
theorem emptyGap {a b : ℕ} (h : gap a b = true) :
    ∀ m : ℕ, a < m → m < b → ¬m.Prime := by
  intro m l u
  have w := List.all_eq_true.mp h (m-a-1) (List.mem_range.mpr (by omega))
  simpa [show a+1+(m-a-1)=m by omega] using w

theorem below {p : ℕ} (hp : p ≤ 653) : p ∈ rocSpanList ↔ rocShortSpan p := by
  have h := List.all_eq_true.mp table p (List.mem_range.mpr (by omega))
  unfold check at h
  generalize neighbors p = v at h
  obtain ⟨q,r⟩ := v
  dsimp only at h
  split at h
  · rename_i bad
    simp only [Bool.not_eq_true',decide_eq_false_iff_not] at h
    refine iff_of_false h ?_
    rintro ⟨i,j,⟨u,w,_,lt,_⟩,_⟩
    have t := u.two_le
    rcases bad with b|b
    · omega
    · exact b w
  · rename_i good
    have pp : p.Prime := by by_contra e; exact good (Or.inr e)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := h
    have tr : rocSpanTriple q p r := ⟨a,pp,b,c,d,emptyGap e,emptyGap f⟩
    by_cases mem : p ∈ rocSpanList
    · simp [mem] at g
      exact iff_of_true mem ⟨q,r,tr,(criterion tr).mpr (yes g)⟩
    · simp [mem] at g
      refine iff_of_false mem ?_
      rintro ⟨i,j,t,lt⟩
      obtain ⟨rfl,rfl⟩ := unique tr t
      exact (not_lt.mpr (no g)) ((criterion t).mp lt)
end SpanTable
