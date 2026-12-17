import Target
import ShuffleRanks

open ShuffleWords ShuffleRanks

universe u_1

theorem wishpool_disproof : ¬ wishpool_target_prop.{u_1} := by
  intro success
  let K := ULift.{u_1} ℚ
  let charZeroK : CharZero K := by
    refine ⟨?_⟩
    intro a b h
    exact (Nat.cast_injective (R := ℚ)) (congrArg ULift.down h)
  obtain ⟨φ, unit, preserves, graded⟩ := @success K inferInstance charZeroK
  have preservesProduct (x y : WordSpace K) :
      φ (product false x y) = product true (φ x) (φ y) := by
    have leftCoeff : firstCoefficient (K := K) false = fun x y =>
        if x = y ∨ (x = 0 ∧ y = 1) then 1 else 0 := by
      funext x y
      simp [firstCoefficient]
    have rightCoeff : firstCoefficient (K := K) true = fun x y =>
        if x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 1 else 0 := by
      funext x y
      simp [firstCoefficient]
    simpa only [ShuffleWords.product, shuffleWords, leftCoeff, rightCoeff, wordProduct] using preserves x y
  have preimage (i : Fin 13) : φ.symm (lowerRows i) ∈ upper := by
    let u := word (K := K) [lowerLeft i]
    let v := word (K := K) (lowerRight i)
    have ug : u ∈ ShuffleWords.grade 1 := word_grade [lowerLeft i]
    have vg : v ∈ ShuffleWords.grade 2 := by
      simpa only [v, lowerRight_length] using word_grade (lowerRight i)
    have preU : φ.symm u ∈ ShuffleWords.grade 1 := by
      rw [ShuffleWords.grade, Finsupp.mem_supported'] at ug ⊢
      exact (graded 1 (φ.symm u)).mpr (by simpa only [LinearEquiv.apply_symm_apply, Set.mem_ofPred_eq] using ug)
    have preV : φ.symm v ∈ ShuffleWords.grade 2 := by
      rw [ShuffleWords.grade, Finsupp.mem_supported'] at vg ⊢
      exact (graded 2 (φ.symm v)).mpr (by simpa only [LinearEquiv.apply_symm_apply, Set.mem_ofPred_eq] using vg)
    have identity : φ.symm (lowerRows i) = product false (φ.symm u) (φ.symm v) := by
      apply φ.injective
      rw [LinearEquiv.apply_symm_apply, preservesProduct, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
      rfl
    rw [identity]
    exact products_mem preU preV
  let vectors (i : Fin 13) : upper (K := K) := ⟨φ.symm (lowerRows i), preimage i⟩
  let transport : upper (K := K) →ₗ[K] (WordSpace K) := φ.toLinearMap.comp (upper (K := K)).subtype
  have mapVectors : transport ∘ vectors = lowerRows := by
    funext i
    change φ (φ.symm (lowerRows i)) = _
    exact φ.apply_symm_apply _
  have ind : LinearIndependent K vectors :=
    LinearIndependent.of_comp transport (mapVectors.symm ▸ @independent K _ charZeroK)
  let : Module.Finite K (upper (K := K)) :=
    Module.Finite.span_of_finite K (Set.finite_range (upperRows (K := K)))
  have lower := ind.fintype_card_le_finrank
  have bound := finrank_range_le_card (R := K) (upperRows (K := K))
  change Module.finrank K (upper (K := K)) ≤ _ at bound
  simp only [Fintype.card_fin] at lower bound
  omega
