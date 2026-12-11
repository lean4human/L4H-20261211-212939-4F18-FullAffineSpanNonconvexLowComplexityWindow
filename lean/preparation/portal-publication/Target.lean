import Mathlib

def wishpool_target_prop : Prop :=
  ∃ (alphabetSize : ℕ) (D : Finset (ℤ × ℤ)) (c : (ℤ × ℤ) → Fin alphabetSize),
    (∃ p : ℤ × ℤ, p ∉ D ∧
      ((p.1 : ℝ), (p.2 : ℝ)) ∈
        convexHull ℝ
          ((fun q : ℤ × ℤ => ((q.1 : ℝ), (q.2 : ℝ))) '' (D : Set (ℤ × ℤ)))) ∧
    Submodule.span ℤ {v : ℤ × ℤ | ∃ x ∈ D, ∃ y ∈ D, v = x - y} = ⊤ ∧
    (Set.range (fun (v : ℤ × ℤ) (d : {x : ℤ × ℤ // x ∈ D}) =>
      c (v + d.val))).ncard ≤ D.card ∧
    (∀ v : ℤ × ℤ, v ≠ 0 → ∃ x : ℤ × ℤ, c (x + v) ≠ c x)
