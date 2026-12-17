import ShuffleWords

open Finset ShuffleWords

namespace ShuffleRanks

variable {K : Type*} [Field K]

private theorem listRecNil {L A : Type*} (nil : A) (cons : L → List L → A → A) :
    List.rec nil cons ([] : List L) = nil := rfl

private theorem listRecCons {L A : Type*} (nil : A) (cons : L → List L → A → A)
    (head : L) (tail : List L) :
    List.rec nil cons (head :: tail) = cons head tail (List.rec nil cons tail) := rfl

noncomputable def upperRows : Fin 12 → (WordSpace K) :=
  ![word [0,0,0], word [0,0,1], word [0,0,2], word [0,1,0], word [0,1,1],
    word [0,1,2], word [1,1,0] + word [1,0,1], word [1,1,1], word [1,1,2],
    word [2,2,0], word [2,2,1], word [2,2,2]]

noncomputable def upper : Submodule K (WordSpace K) := Submodule.span K (Set.range (upperRows (K := K)))

private theorem in_upper (j : Fin 12) : upperRows (K := K) j ∈ upper (K := K) :=
  Submodule.subset_span ⟨j, rfl⟩

private theorem small_product (a b c : Letter) :
    product false (word (K := K) [a]) (word [b,c]) ∈ upper (K := K) := by
  have double (j : Fin 12) : upperRows (K := K) j + upperRows (K := K) j ∈ upper (K := K) :=
    (upper (K := K)).add_mem (in_upper j) (in_upper j)
  have triple (j : Fin 12) : upperRows (K := K) j + upperRows (K := K) j + upperRows (K := K) j ∈ upper (K := K) :=
    (upper (K := K)).add_mem (double j) (in_upper j)
  rw [product_word]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [shuffleWords, wordProduct, listRecCons, listRecNil, firstCoefficient, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.mapDomain_add, Finsupp.mapDomain_zero, Finsupp.mapDomain_smul]
  all_goals first
    | exact in_upper 1
    | exact in_upper 2
    | exact in_upper 3
    | exact in_upper 4
    | exact in_upper 5
    | exact in_upper 6
    | exact in_upper 8
    | exact in_upper 9
    | exact in_upper 10
    | exact double 1
    | exact double 4
    | simpa [upperRows, word, add_assoc, add_comm, add_left_comm] using triple 0
    | simpa [upperRows, word, add_assoc, add_comm, add_left_comm] using triple 7
    | simpa [upperRows, word, add_assoc, add_comm, add_left_comm] using triple 11

theorem products_mem {x y : (WordSpace K)} (hx : x ∈ grade 1) (hy : y ∈ grade 2) :
    product false x y ∈ upper (K := K) := by
  have lemmaY (a : Letter) : grade (K := K) 2 ≤ (upper (K := K)).comap (productLinear false (word (K := K) [a])) := by
    rw [ShuffleWords.grade, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro v ⟨u, hu, rfl⟩
    change u.length = 2 at hu
    obtain ⟨b, c, rfl⟩ : ∃ b c : Letter, u = [b,c] := by
      cases u with
      | nil => simp at hu
      | cons b t =>
        cases t with
        | nil => simp at hu
        | cons c t =>
          cases t with
          | nil => exact ⟨b,c,rfl⟩
          | cons d t => simp at hu
    change productLinear false (word (K := K) [a]) (word [b,c]) ∈ upper
    rw [productLinear_eq]
    exact small_product a b c
  have lemmaX : grade (K := K) 1 ≤ (upper (K := K)).comap ((productLinear false).flip y) := by
    rw [ShuffleWords.grade, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro v ⟨u, hu, rfl⟩
    change u.length = 1 at hu
    obtain ⟨a, rfl⟩ : ∃ a : Letter, u = [a] := by
      cases u with
      | nil => simp at hu
      | cons a t =>
        cases t with
        | nil => exact ⟨a,rfl⟩
        | cons b t => simp at hu
    exact lemmaY a hy
  have h : productLinear false x y ∈ upper (K := K) := lemmaX hx
  rwa [productLinear_eq] at h

noncomputable def lowerLeft : Fin 13 → Letter :=
  ![0,0,0,0,0,0,1,1,1,1,2,2,2]

noncomputable def lowerRight : Fin 13 → Word :=
  ![[0,0], [0,1], [0,2], [1,0], [1,1], [1,2], [0,1], [0,2], [1,1], [1,2],
    [2,0], [2,1], [2,2]]

noncomputable def lowerRows (i : Fin 13) : (WordSpace K) :=
  product true (word [lowerLeft i]) (word (lowerRight i))

theorem lowerRight_length (i : Fin 13) : (lowerRight i).length = 2 := by
  fin_cases i <;> rfl

variable [CharZero K]

theorem independent : LinearIndependent K (lowerRows (K := K)) := by
  rw [linearIndependent_iff']
  intro s g linear i hi
  let a : Fin 13 → K := fun i => if i ∈ s then g i else 0
  have eq : (∑ j, a j • lowerRows (K := K) j) = 0 := by
    change (∑ j, (if j ∈ s then g j else 0) • lowerRows (K := K) j) = 0
    simpa only [ite_smul, zero_smul, ← sum_filter, filter_mem_eq_inter, univ_inter] using linear
  have coeff (w : Word) : (∑ j, a j * lowerRows (K := K) j w) = 0 := by
    have ev := congrFun (congrArg DFunLike.coe eq) w
    simpa [Finsupp.finsetSum_apply, Finsupp.smul_apply] using ev
  have coordAAA := coeff [0,0,0]
  have coordAAB := coeff [0,0,1]
  have coordAAC := coeff [0,0,2]
  have coordBAA := coeff [1,0,0]
  have coordBBA := coeff [1,1,0]
  have coordABC := coeff [0,1,2]
  have coordABB := coeff [0,1,1]
  have coordBAC := coeff [1,0,2]
  have coordBBB := coeff [1,1,1]
  have coordBBC := coeff [1,1,2]
  have coordCCA := coeff [2,2,0]
  have coordCCB := coeff [2,2,1]
  have coordCCC := coeff [2,2,2]
  norm_num [lowerRows, lowerLeft, lowerRight, Fin.sum_univ_succ, product_word, shuffleWords, wordProduct, listRecCons, listRecNil, firstCoefficient, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_add,
    Finsupp.mapDomain_zero, Finsupp.mapDomain_smul, Finsupp.single_apply] at coordAAA coordAAB coordAAC coordBAA coordBBA coordABC coordABB coordBAC coordBBB coordBBC coordCCA coordCCB coordCCC
  have allZero : a i = 0 := by
    fin_cases i
    · exact coordAAA
    · exact coordAAB
    · exact coordAAC
    · exact coordBAA
    · exact coordBBA
    · exact coordABC
    · change a 6 = 0
      rw [coordBBA, zero_add, mul_eq_zero] at coordABB
      exact coordABB.resolve_right (by norm_num)
    · exact coordBAC
    · exact coordBBB
    · exact coordBBC
    · exact coordCCA
    · exact coordCCB
    · exact coordCCC
  simpa [a, hi] using allZero

end ShuffleRanks
