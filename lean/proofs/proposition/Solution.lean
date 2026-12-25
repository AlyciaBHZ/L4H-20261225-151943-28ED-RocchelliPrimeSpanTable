import Target
import Finish

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨by decide,?_,?_⟩
  · intro i j lt b
    exact SpanTable.ordered i j lt b
  · intro p
    exact ⟨fun h => ⟨SpanTable.bounded p h,(SpanTable.below (SpanTable.bounded p h)).mp h⟩,
      fun ⟨h,a⟩ => (SpanTable.below h).mpr a⟩
