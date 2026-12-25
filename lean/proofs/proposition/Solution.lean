import Target
import Table
open PrimeSpan

theorem wishpool_solution : wishpool_target_prop := by
  have len : rocSpanList.length = 57 := by decide
  refine ⟨len,?_,?_⟩
  · intro i j ij hj
    have h2 : j < rocSpanList.length := by omega
    have h1 := lt_trans ij h2
    rw [List.getD_eq_getElem _ _ h1,List.getD_eq_getElem _ _ h2]
    exact List.pairwise_iff_getElem.mp sorted i j h1 h2 ij
  · intro p
    have equiv (h : p ≤ 653) := good p (certified p h)
    constructor
    · intro hp
      have h := of_decide_eq_true (List.all_eq_true.mp small p hp)
      exact ⟨h,(equiv h).mp hp⟩
    · exact fun h => (equiv h.1).mpr h.2
