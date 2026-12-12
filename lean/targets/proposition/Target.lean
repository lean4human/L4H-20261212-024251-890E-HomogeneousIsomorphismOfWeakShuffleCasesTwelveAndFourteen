import Mathlib

universe u

def wishpool_target_prop : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K],
    let Words := List (Fin 3) →₀ K
    let coeffTwelve (x y : Fin 3) : K :=
      if x = y ∨ (x = 0 ∧ y = 1) then 1 else 0
    let coeffFourteen (x y : Fin 3) : K :=
      if x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 1 else 0
    let wordProduct (coeff : Fin 3 → Fin 3 → K) :
        List (Fin 3) → List (Fin 3) → Words :=
      List.rec (motive := fun _ => List (Fin 3) → Words)
        (fun v => Finsupp.single v 1)
        (fun x u leftProduct =>
          List.rec (motive := fun _ => Words)
            (Finsupp.single (x :: u) 1)
            (fun y v rightProduct =>
              coeff x y • Finsupp.lmapDomain K K (List.cons x) (leftProduct (y :: v)) +
                coeff y x • Finsupp.lmapDomain K K (List.cons y) rightProduct))
    let product (coeff : Fin 3 → Fin 3 → K) (p q : Words) : Words :=
      p.sum fun u a => q.sum fun v b => (a * b) • wordProduct coeff u v
    ∃ Φ : Words ≃ₗ[K] Words,
      Φ (Finsupp.single [] 1) = Finsupp.single [] 1 ∧
      (∀ p q : Words, Φ (product coeffTwelve p q) = product coeffFourteen (Φ p) (Φ q)) ∧
      (∀ (n : ℕ) (p : Words),
        (∀ w : List (Fin 3), w.length ≠ n → p w = 0) ↔
          (∀ w : List (Fin 3), w.length ≠ n → Φ p w = 0))
