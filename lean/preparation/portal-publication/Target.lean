import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder

def wishpool_target_prop : Prop :=
  let finiteCase : Prop :=
    ∃ (d n : ℕ) (rank : Fin n → ℕ)
      (K : (x : Fin n) → Fin (rank x) → Matrix (Fin d) (Fin d) ℂ),
      let M := Matrix (Fin d) (Fin d) ℂ
      let isSubObservable := fun (A : Fin n → M) =>
        (∀ x, (A x).PosSemidef) ∧ (1 - ∑ x, A x).PosSemidef
      let image : Set (Fin n → M) :=
        {A | ∃ a : M, (a.PosSemidef ∧ (1 - a).PosSemidef) ∧
          A = fun x => ∑ j : Fin (rank x), (K x j).conjTranspose * a * K x j}
      (∑ x : Fin n, ∑ j : Fin (rank x), (K x j).conjTranspose * K x j) = 1 ∧
      ¬ ((∀ A ∈ image, isSubObservable A) ∧
        ∃ Z ∈ image, (isSubObservable Z ∧ (∑ x, Z x) = 1) ∧
          (∀ A ∈ image, Z - A ∈ image) ∧
          ∀ A ∈ image, ∀ B ∈ image, isSubObservable (A + B) → A + B ∈ image)
  finiteCase ∨
    ∃ (H Ω : Type) (norm : NormedAddCommGroup H),
      letI := norm
      ∃ (space : InnerProductSpace ℂ H) (measurable : MeasurableSpace Ω),
        letI := space
        letI := measurable
        let Op := H →L[ℂ] H
        let Event := {s : Set Ω // MeasurableSet s}
        let whole : Event := ⟨Set.univ, MeasurableSet.univ⟩
        let positive := fun (A : Op) =>
          ∀ v : H, let q := inner ℂ v (A v); 0 ≤ q.re ∧ q.im = 0
        let effect := fun (A : Op) => positive A ∧ positive (1 - A)
        let positiveBlock := fun (m : ℕ) (A : Fin m → Fin m → Op) =>
          ∀ v : Fin m → H,
            let q := ∑ i : Fin m, ∑ j : Fin m, inner ℂ (v i) (A i j (v j))
            0 ≤ q.re ∧ q.im = 0
        let isPositiveSupremum := fun (S : Set Op) (A : Op) =>
          (∀ B ∈ S, positive (A - B)) ∧
          ∀ C : Op, (∀ B ∈ S, positive (C - B)) → positive (C - A)
        let normal := fun (F : Op →L[ℂ] Op) =>
          ∀ S : Set Op, S.Nonempty → (∀ A ∈ S, positive A) →
            (∀ A ∈ S, ∀ B ∈ S, ∃ C ∈ S, positive (C - A) ∧ positive (C - B)) →
            ∀ A : Op, isPositiveSupremum S A → isPositiveSupremum (Set.image (fun A => F A) S) (F A)
        let eventUnion := fun (events : ℕ → Event) =>
          (⟨⋃ i, (events i).1, MeasurableSet.iUnion (fun i => (events i).2)⟩ : Event)
        let countablyAdditive := fun (A : Event → Op) =>
          ∀ events : ℕ → Event,
            Pairwise (fun i j => Disjoint (events i).1 (events j).1) →
            ∀ v : H, HasSum (fun i => A (events i) v) (A (eventUnion events) v)
        let isSubObservable := fun (A : Event → Op) =>
          (∀ s, effect (A s)) ∧ countablyAdditive A
        CompleteSpace H ∧ (¬ FiniteDimensional ℂ H ∨ ¬ Finite Ω) ∧
        ∃ J : Event → (Op →L[ℂ] Op),
          (∀ s m (A : Fin m → Fin m → Op),
            positiveBlock m A → positiveBlock m (fun i j => J s (A i j))) ∧
          (∀ s, normal (J s)) ∧
          (∀ A : Op, countablyAdditive (fun s => J s A)) ∧
          J whole 1 = 1 ∧
          let image : Set (Event → Op) := {A | ∃ a : Op, effect a ∧ A = fun s => J s a}
          ¬ ((∀ A ∈ image, isSubObservable A) ∧
            ∃ Z ∈ image, (isSubObservable Z ∧ Z whole = 1) ∧
              (∀ A ∈ image, Z - A ∈ image) ∧
              ∀ A ∈ image, ∀ B ∈ image, isSubObservable (A + B) → A + B ∈ image)
