import Mathlib

namespace ShuffleWords

open Finset

abbrev Letter := Fin 3
abbrev Word := List Letter
abbrev WordSpace (K : Type*) [Zero K] := Word →₀ K

variable {K : Type*} [Field K]

def firstCoefficient (caseFourteen : Bool) (x y : Letter) : K :=
  if x = y ∨ (x = 0 ∧ y = 1) ∨ (caseFourteen = true ∧ x = 1 ∧ y = 0) then 1 else 0

noncomputable def wordProduct (coeff : Letter → Letter → K) : Word → Word → WordSpace K :=
  List.rec (motive := fun _ => Word → WordSpace K)
    (fun v => Finsupp.single v 1)
    (fun x u leftProduct =>
      List.rec (motive := fun _ => WordSpace K)
        (Finsupp.single (x :: u) 1)
        (fun y v rightProduct =>
          coeff x y • Finsupp.lmapDomain K K (List.cons x) (leftProduct (y :: v)) +
            coeff y x • Finsupp.lmapDomain K K (List.cons y) rightProduct))

noncomputable def shuffleWords (which : Bool) (u v : Word) : WordSpace K :=
  wordProduct (firstCoefficient which) u v

noncomputable def product (caseFourteen : Bool) (x y : (WordSpace K)) : (WordSpace K) :=
  x.sum fun u r => y.sum fun v s => (r * s) • shuffleWords caseFourteen u v

noncomputable def word (u : Word) : (WordSpace K) := Finsupp.single u 1

theorem product_word (which : Bool) (u v : Word) :
    product which (word (K := K) u) (word (K := K) v) = shuffleWords which u v := by
  simp [product, word, Finsupp.sum_single_index]

noncomputable def productLinear (which : Bool) : (WordSpace K) →ₗ[K] (WordSpace K) →ₗ[K] (WordSpace K) :=
  Finsupp.lsum K (fun u => (LinearMap.lsmul K _).flip
    (Finsupp.lsum K (fun v => (LinearMap.lsmul K _).flip (shuffleWords which u v))))

theorem productLinear_eq (which : Bool) (x y : (WordSpace K)) :
    productLinear which x y = product which x y := by
  unfold productLinear product
  rw [Finsupp.lsum_apply, Finsupp.sum, LinearMap.sum_apply]
  unfold Finsupp.sum
  apply sum_congr rfl
  intro u _
  simp only [LinearMap.flip_apply, LinearMap.lsmul_apply, LinearMap.smul_apply,
    Finsupp.lsum_apply, Finsupp.smul_sum, smul_smul]
  rfl

def grade (n : ℕ) : Submodule K (WordSpace K) := Finsupp.supported K K {u | u.length = n}

theorem word_grade (u : Word) : word (K := K) u ∈ grade u.length := by
  rw [grade, Finsupp.mem_supported']
  intro v h
  have hv : v ≠ u := fun e => h (by simp [e])
  simp [word, Finsupp.single_eq_of_ne hv]

end ShuffleWords
