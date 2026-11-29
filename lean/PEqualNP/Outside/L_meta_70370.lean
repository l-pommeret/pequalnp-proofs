import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70370 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15961153 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or,  [3, 4]⟩,
    ⟨.or,  [2, 10]⟩,
    ⟨.or,  [5, 6]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or,  [13, 14]⟩,
    ⟨.or,  [15, 16]⟩,
    ⟨.or,  [18, 19]⟩,
    ⟨.or,  [20, 17]⟩
  ], 21⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp
  · intro j hj i hi
    change j < 12 at hj
    interval_cases j
    · change i ∈ ([3, 4] : List ℕ) at hi
      simp at hi
      omega
    · change i ∈ ([2, 10] : List ℕ) at hi
      simp at hi
      omega
    · change i ∈ ([5, 6] : List ℕ) at hi
      simp at hi
      omega
    · change i ∈ ([0, 5] : List ℕ) at hi
      simp at hi
      omega
    · change i ∈ ([1, 6] : List ℕ) at hi
      simp at hi
      omega
    · change i ∈ ([11, 12] : List ℕ) at hi
      simp at hi
      omega
    · change i ∈ ([10, 7] : List ℕ) at hi
      simp at hi
      omega
    · change i ∈ ([4, 8] : List ℕ) at hi
      simp at hi
      omega
    · change i ∈ ([13, 14] : List ℕ) at hi
      simp at hi
      omega
    · change i ∈ ([15, 16] : List ℕ) at hi
      simp at hi
      omega
    · change i ∈ ([18, 19] : List ℕ) at hi
      simp at hi
      omega
    · change i ∈ ([20, 17] : List ℕ) at hi
      simp at hi
      omega
  · decide
  · decide
