import Target

/-- Membership in the tiling: on residue classes of the first coordinate modulo three, two layers of
vertical bricks and one layer of horizontal bricks, each with a single shifted strip. -/
def K4.memT (p : ℤ × ℤ) : Prop :=
  p.2 % 2 = 0 ∧
  ((p.1 % 3 = 1 ∧ (p.2 / 2) % 2 = 0 ∧
      ((p.2 / 2 = 0 ∧ (p.1 / 3) % 2 = 1) ∨ (p.2 / 2 ≠ 0 ∧ (p.1 / 3) % 2 = 0))) ∨
   (p.1 % 3 ≠ 1 ∧ (p.1 / 3) % 2 = 0 ∧
      ((p.1 / 3 = 0 ∧ (p.2 / 2) % 2 = 1) ∨ (p.1 / 3 ≠ 0 ∧ (p.2 / 2) % 2 = 0))))

instance K4.decMemT : DecidablePred K4.memT := fun p => by
  unfold K4.memT
  infer_instance

/-- The window: the reflection of the cluster `{0, (3,0)} + {0, (1,1)} + {0, (0,2)}`. -/
def K4.dD : Fin 8 → ℤ × ℤ := ![(0,0),(-3,0),(0,-2),(-3,-2),(-1,-1),(-4,-1),(-1,-3),(-4,-3)]

def K4.memD (x y : ℤ) (l : Fin 8) : Prop := K4.memT (x + (K4.dD l).1, y + (K4.dD l).2)


theorem K4.c0_0 (x y : ℤ) (hx : x = 0) (hy : y = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨2, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c0_1 (x y : ℤ) (hx : x = 0) (hy : y = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨5, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c0_2 (x y : ℤ) (hx : x = 0) (hy : y = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨0, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c0_3 (x y : ℤ) (hx : x = 0) (hy : y = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨7, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c0_4 (x y : ℤ) (hx : x = 0) (hy : y = 4) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨2, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c0_5 (x y : ℤ) (hx : x = 0) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨2, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c0_6 (x y : ℤ) (hx : x = 0) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨5, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c0_7 (x y : ℤ) (hx : x = 0) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨0, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c0_8 (x y : ℤ) (hx : x = 0) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨7, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c1_0 (x y : ℤ) (hx : x = 1) (hy : y = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨1, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c1_1 (x y : ℤ) (hx : x = 1) (hy : y = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨6, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c1_2 (x y : ℤ) (hx : x = 1) (hy : y = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨3, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c1_3 (x y : ℤ) (hx : x = 1) (hy : y = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨4, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c1_4 (x y : ℤ) (hx : x = 1) (hy : y = 4) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨0, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c1_5 (x y : ℤ) (hx : x = 1) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨0, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c1_6 (x y : ℤ) (hx : x = 1) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨6, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c1_7 (x y : ℤ) (hx : x = 1) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨2, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c1_8 (x y : ℤ) (hx : x = 1) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨4, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c2_0 (x y : ℤ) (hx : x = 2) (hy : y = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨2, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c2_1 (x y : ℤ) (hx : x = 2) (hy : y = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨5, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c2_2 (x y : ℤ) (hx : x = 2) (hy : y = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨0, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c2_3 (x y : ℤ) (hx : x = 2) (hy : y = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨7, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c2_4 (x y : ℤ) (hx : x = 2) (hy : y = 4) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨2, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c2_5 (x y : ℤ) (hx : x = 2) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨2, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c2_6 (x y : ℤ) (hx : x = 2) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨4, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c2_7 (x y : ℤ) (hx : x = 2) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨0, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c2_8 (x y : ℤ) (hx : x = 2) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨6, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c3_0 (x y : ℤ) (hx : x = 3) (hy : y = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨3, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c3_1 (x y : ℤ) (hx : x = 3) (hy : y = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨6, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c3_2 (x y : ℤ) (hx : x = 3) (hy : y = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨1, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c3_3 (x y : ℤ) (hx : x = 3) (hy : y = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨4, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c3_4 (x y : ℤ) (hx : x = 3) (hy : y = 4) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨3, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c3_5 (x y : ℤ) (hx : x = 3) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨3, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c3_6 (x y : ℤ) (hx : x = 3) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨6, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c3_7 (x y : ℤ) (hx : x = 3) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨1, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c3_8 (x y : ℤ) (hx : x = 3) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨4, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c4_0 (x y : ℤ) (hx : x = 4) (hy : y = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨0, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c4_1 (x y : ℤ) (hx : x = 4) (hy : y = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨7, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c4_2 (x y : ℤ) (hx : x = 4) (hy : y = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨2, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c4_3 (x y : ℤ) (hx : x = 4) (hy : y = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨5, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c4_4 (x y : ℤ) (hx : x = 4) (hy : y = 4) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨1, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c4_5 (x y : ℤ) (hx : x = 4) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨1, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c4_6 (x y : ℤ) (hx : x = 4) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨7, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c4_7 (x y : ℤ) (hx : x = 4) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨3, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c4_8 (x y : ℤ) (hx : x = 4) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨5, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c5_0 (x y : ℤ) (hx : x = 5) (hy : y = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨3, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c5_1 (x y : ℤ) (hx : x = 5) (hy : y = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨4, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c5_2 (x y : ℤ) (hx : x = 5) (hy : y = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨1, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c5_3 (x y : ℤ) (hx : x = 5) (hy : y = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨6, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c5_4 (x y : ℤ) (hx : x = 5) (hy : y = 4) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨3, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c5_5 (x y : ℤ) (hx : x = 5) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨3, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c5_6 (x y : ℤ) (hx : x = 5) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨5, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c5_7 (x y : ℤ) (hx : x = 5) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨1, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c5_8 (x y : ℤ) (hx : x = 5) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨7, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c6_0 (x y : ℤ) (hx : x = 6) (hy : y = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨0, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c6_1 (x y : ℤ) (hx : x = 6) (hy : y = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨7, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c6_2 (x y : ℤ) (hx : x = 6) (hy : y = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨2, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c6_3 (x y : ℤ) (hx : x = 6) (hy : y = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨5, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c6_4 (x y : ℤ) (hx : x = 6) (hy : y = 4) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨0, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c6_5 (x y : ℤ) (hx : x = 6) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨0, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c6_6 (x y : ℤ) (hx : x = 6) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨7, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c6_7 (x y : ℤ) (hx : x = 6) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨2, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c6_8 (x y : ℤ) (hx : x = 6) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨5, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c7_0 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 0) (hy : y = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨0, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c7_1 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 0) (hy : y = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨5, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c7_2 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 0) (hy : y = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨2, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c7_3 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 0) (hy : y = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨7, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c7_4 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 0) (hy : y = 4) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨0, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c7_5 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 0) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨0, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c7_6 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 0) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨5, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c7_7 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 0) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨2, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c7_8 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 0) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨7, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c8_0 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 1) (hy : y = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨1, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c8_1 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 1) (hy : y = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨4, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c8_2 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 1) (hy : y = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨3, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c8_3 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 1) (hy : y = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨6, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c8_4 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 1) (hy : y = 4) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨0, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c8_5 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 1) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨0, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c8_6 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 1) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨4, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c8_7 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 1) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨2, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c8_8 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 1) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨6, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c9_0 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 2) (hy : y = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨0, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c9_1 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 2) (hy : y = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨5, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c9_2 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 2) (hy : y = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨2, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c9_3 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 2) (hy : y = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨7, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c9_4 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 2) (hy : y = 4) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨0, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c9_5 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 2) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨0, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c9_6 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 2) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨4, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c9_7 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 2) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨2, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c9_8 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 2) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨6, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c10_0 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 3) (hy : y = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨1, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c10_1 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 3) (hy : y = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨4, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c10_2 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 3) (hy : y = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨3, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c10_3 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 3) (hy : y = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨6, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c10_4 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 3) (hy : y = 4) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨1, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c10_5 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 3) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨1, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c10_6 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 3) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨4, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c10_7 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 3) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨3, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c10_8 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 3) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨6, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c11_0 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 4) (hy : y = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨0, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c11_1 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 4) (hy : y = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨5, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c11_2 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 4) (hy : y = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨2, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c11_3 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 4) (hy : y = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨7, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c11_4 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 4) (hy : y = 4) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨1, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c11_5 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 4) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨1, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c11_6 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 4) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨5, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c11_7 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 4) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨3, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c11_8 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 4) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨7, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c12_0 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 5) (hy : y = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨1, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c12_1 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 5) (hy : y = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨4, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c12_2 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 5) (hy : y = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨3, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c12_3 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 5) (hy : y = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨6, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c12_4 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 5) (hy : y = 4) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨1, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c12_5 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 5) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 0) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨1, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c12_6 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 5) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 1) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨5, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c12_7 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 5) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 2) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨3, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.c12_8 (x y : ℤ) (hx : (x < 0 ∨ 7 ≤ x) ∧ x % 6 = 5) (hy : (y < 0 ∨ 5 ≤ y) ∧ y % 4 = 3) :
    ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  refine ⟨7, ?_, ?_⟩
  · simp only [K4.memD, K4.dD, K4.memT]
    simp
    omega
  · intro l hl
    fin_cases l <;> simp [K4.memD, K4.dD, K4.memT] at hl ⊢ <;> omega

theorem K4.tile (x y : ℤ) : ∃ k, K4.memD x y k ∧ ∀ l, K4.memD x y l → l = k := by
  have hxs : (x = 0) ∨ (x = 1) ∨ (x = 2) ∨ (x = 3) ∨ (x = 4) ∨ (x = 5) ∨ (x = 6) ∨ ((x < 0 ∨ 7 ≤ x) ∧ x % 6 = 0) ∨ ((x < 0 ∨ 7 ≤ x) ∧ x % 6 = 1) ∨ ((x < 0 ∨ 7 ≤ x) ∧ x % 6 = 2) ∨ ((x < 0 ∨ 7 ≤ x) ∧ x % 6 = 3) ∨ ((x < 0 ∨ 7 ≤ x) ∧ x % 6 = 4) ∨ ((x < 0 ∨ 7 ≤ x) ∧ x % 6 = 5) := by omega
  have hys : (y = 0) ∨ (y = 1) ∨ (y = 2) ∨ (y = 3) ∨ (y = 4) ∨ ((y < 0 ∨ 5 ≤ y) ∧ y % 4 = 0) ∨ ((y < 0 ∨ 5 ≤ y) ∧ y % 4 = 1) ∨ ((y < 0 ∨ 5 ≤ y) ∧ y % 4 = 2) ∨ ((y < 0 ∨ 5 ≤ y) ∧ y % 4 = 3) := by omega
  rcases hxs with hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx
  · rcases hys with hy|hy|hy|hy|hy|hy|hy|hy|hy
    · exact K4.c0_0 x y hx hy
    · exact K4.c0_1 x y hx hy
    · exact K4.c0_2 x y hx hy
    · exact K4.c0_3 x y hx hy
    · exact K4.c0_4 x y hx hy
    · exact K4.c0_5 x y hx hy
    · exact K4.c0_6 x y hx hy
    · exact K4.c0_7 x y hx hy
    · exact K4.c0_8 x y hx hy
  · rcases hys with hy|hy|hy|hy|hy|hy|hy|hy|hy
    · exact K4.c1_0 x y hx hy
    · exact K4.c1_1 x y hx hy
    · exact K4.c1_2 x y hx hy
    · exact K4.c1_3 x y hx hy
    · exact K4.c1_4 x y hx hy
    · exact K4.c1_5 x y hx hy
    · exact K4.c1_6 x y hx hy
    · exact K4.c1_7 x y hx hy
    · exact K4.c1_8 x y hx hy
  · rcases hys with hy|hy|hy|hy|hy|hy|hy|hy|hy
    · exact K4.c2_0 x y hx hy
    · exact K4.c2_1 x y hx hy
    · exact K4.c2_2 x y hx hy
    · exact K4.c2_3 x y hx hy
    · exact K4.c2_4 x y hx hy
    · exact K4.c2_5 x y hx hy
    · exact K4.c2_6 x y hx hy
    · exact K4.c2_7 x y hx hy
    · exact K4.c2_8 x y hx hy
  · rcases hys with hy|hy|hy|hy|hy|hy|hy|hy|hy
    · exact K4.c3_0 x y hx hy
    · exact K4.c3_1 x y hx hy
    · exact K4.c3_2 x y hx hy
    · exact K4.c3_3 x y hx hy
    · exact K4.c3_4 x y hx hy
    · exact K4.c3_5 x y hx hy
    · exact K4.c3_6 x y hx hy
    · exact K4.c3_7 x y hx hy
    · exact K4.c3_8 x y hx hy
  · rcases hys with hy|hy|hy|hy|hy|hy|hy|hy|hy
    · exact K4.c4_0 x y hx hy
    · exact K4.c4_1 x y hx hy
    · exact K4.c4_2 x y hx hy
    · exact K4.c4_3 x y hx hy
    · exact K4.c4_4 x y hx hy
    · exact K4.c4_5 x y hx hy
    · exact K4.c4_6 x y hx hy
    · exact K4.c4_7 x y hx hy
    · exact K4.c4_8 x y hx hy
  · rcases hys with hy|hy|hy|hy|hy|hy|hy|hy|hy
    · exact K4.c5_0 x y hx hy
    · exact K4.c5_1 x y hx hy
    · exact K4.c5_2 x y hx hy
    · exact K4.c5_3 x y hx hy
    · exact K4.c5_4 x y hx hy
    · exact K4.c5_5 x y hx hy
    · exact K4.c5_6 x y hx hy
    · exact K4.c5_7 x y hx hy
    · exact K4.c5_8 x y hx hy
  · rcases hys with hy|hy|hy|hy|hy|hy|hy|hy|hy
    · exact K4.c6_0 x y hx hy
    · exact K4.c6_1 x y hx hy
    · exact K4.c6_2 x y hx hy
    · exact K4.c6_3 x y hx hy
    · exact K4.c6_4 x y hx hy
    · exact K4.c6_5 x y hx hy
    · exact K4.c6_6 x y hx hy
    · exact K4.c6_7 x y hx hy
    · exact K4.c6_8 x y hx hy
  · rcases hys with hy|hy|hy|hy|hy|hy|hy|hy|hy
    · exact K4.c7_0 x y hx hy
    · exact K4.c7_1 x y hx hy
    · exact K4.c7_2 x y hx hy
    · exact K4.c7_3 x y hx hy
    · exact K4.c7_4 x y hx hy
    · exact K4.c7_5 x y hx hy
    · exact K4.c7_6 x y hx hy
    · exact K4.c7_7 x y hx hy
    · exact K4.c7_8 x y hx hy
  · rcases hys with hy|hy|hy|hy|hy|hy|hy|hy|hy
    · exact K4.c8_0 x y hx hy
    · exact K4.c8_1 x y hx hy
    · exact K4.c8_2 x y hx hy
    · exact K4.c8_3 x y hx hy
    · exact K4.c8_4 x y hx hy
    · exact K4.c8_5 x y hx hy
    · exact K4.c8_6 x y hx hy
    · exact K4.c8_7 x y hx hy
    · exact K4.c8_8 x y hx hy
  · rcases hys with hy|hy|hy|hy|hy|hy|hy|hy|hy
    · exact K4.c9_0 x y hx hy
    · exact K4.c9_1 x y hx hy
    · exact K4.c9_2 x y hx hy
    · exact K4.c9_3 x y hx hy
    · exact K4.c9_4 x y hx hy
    · exact K4.c9_5 x y hx hy
    · exact K4.c9_6 x y hx hy
    · exact K4.c9_7 x y hx hy
    · exact K4.c9_8 x y hx hy
  · rcases hys with hy|hy|hy|hy|hy|hy|hy|hy|hy
    · exact K4.c10_0 x y hx hy
    · exact K4.c10_1 x y hx hy
    · exact K4.c10_2 x y hx hy
    · exact K4.c10_3 x y hx hy
    · exact K4.c10_4 x y hx hy
    · exact K4.c10_5 x y hx hy
    · exact K4.c10_6 x y hx hy
    · exact K4.c10_7 x y hx hy
    · exact K4.c10_8 x y hx hy
  · rcases hys with hy|hy|hy|hy|hy|hy|hy|hy|hy
    · exact K4.c11_0 x y hx hy
    · exact K4.c11_1 x y hx hy
    · exact K4.c11_2 x y hx hy
    · exact K4.c11_3 x y hx hy
    · exact K4.c11_4 x y hx hy
    · exact K4.c11_5 x y hx hy
    · exact K4.c11_6 x y hx hy
    · exact K4.c11_7 x y hx hy
    · exact K4.c11_8 x y hx hy
  · rcases hys with hy|hy|hy|hy|hy|hy|hy|hy|hy
    · exact K4.c12_0 x y hx hy
    · exact K4.c12_1 x y hx hy
    · exact K4.c12_2 x y hx hy
    · exact K4.c12_3 x y hx hy
    · exact K4.c12_4 x y hx hy
    · exact K4.c12_5 x y hx hy
    · exact K4.c12_6 x y hx hy
    · exact K4.c12_7 x y hx hy
    · exact K4.c12_8 x y hx hy


def K4.D : Finset (ℤ × ℤ) := Finset.univ.image K4.dD

def K4.c (p : ℤ × ℤ) : Fin 2 := if K4.memT p then 1 else 0

theorem K4.dD_inj : Function.Injective K4.dD := by decide

theorem K4.D_card : K4.D.card = 8 := by
  rw [K4.D, Finset.card_image_of_injective _ K4.dD_inj]
  rfl

theorem K4.hull : ∃ p : ℤ × ℤ, p ∉ K4.D ∧
    ((p.1 : ℝ), (p.2 : ℝ)) ∈
      convexHull ℝ ((fun q : ℤ × ℤ => ((q.1 : ℝ), (q.2 : ℝ))) '' (K4.D : Set (ℤ × ℤ))) := by
  refine ⟨(-1, 0), by decide, ?_⟩
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈
      (fun q : ℤ × ℤ => ((q.1 : ℝ), (q.2 : ℝ))) '' (K4.D : Set (ℤ × ℤ)) :=
    ⟨(0, 0), by decide, by simp⟩
  have h3 : ((-3 : ℝ), (0 : ℝ)) ∈
      (fun q : ℤ × ℤ => ((q.1 : ℝ), (q.2 : ℝ))) '' (K4.D : Set (ℤ × ℤ)) :=
    ⟨(-3, 0), by decide, by simp⟩
  apply segment_subset_convexHull h0 h3
  refine ⟨2 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, ?_⟩
  ext <;> simp

theorem K4.span :
    Submodule.span ℤ {v : ℤ × ℤ | ∃ x ∈ K4.D, ∃ y ∈ K4.D, v = x - y} = ⊤ := by
  set S := Submodule.span ℤ {v : ℤ × ℤ | ∃ x ∈ K4.D, ∃ y ∈ K4.D, v = x - y}
  have hS : ∀ u ∈ K4.D, ∀ w ∈ K4.D, u - w ∈ S :=
    fun u hu w hw => Submodule.subset_span ⟨u, hu, w, hw, rfl⟩
  have h30 : ((3 : ℤ), (0 : ℤ)) ∈ S := by
    simpa using hS (0, 0) (by decide) (-3, 0) (by decide)
  have h11 : ((1 : ℤ), (1 : ℤ)) ∈ S := by
    simpa using hS (0, 0) (by decide) (-1, -1) (by decide)
  have h02 : ((0 : ℤ), (2 : ℤ)) ∈ S := by
    simpa using hS (0, 0) (by decide) (0, -2) (by decide)
  have e1 : ((1 : ℤ), (0 : ℤ)) ∈ S := by
    have := S.add_mem (S.sub_mem h30 (S.smul_mem (2 : ℤ) h11)) h02
    convert this using 1
    ext <;> simp
  have e2 : ((0 : ℤ), (1 : ℤ)) ∈ S := by
    have := S.sub_mem h11 e1
    convert this using 1
    ext <;> simp
  rw [eq_top_iff]
  rintro ⟨a, b⟩ -
  have := S.add_mem (S.smul_mem a e1) (S.smul_mem b e2)
  convert this using 1
  ext <;> simp

theorem K4.mem_D {d : ℤ × ℤ} (hd : d ∈ K4.D) : ∃ l, K4.dD l = d := by
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hd
  exact ⟨l, rfl⟩

theorem K4.pattern (v : ℤ × ℤ) : ∃ e ∈ K4.D,
    (fun d : {x : ℤ × ℤ // x ∈ K4.D} => K4.c (v + d.val)) =
      fun d => if d.val = e then 1 else 0 := by
  obtain ⟨k, hk, hu⟩ := K4.tile v.1 v.2
  refine ⟨K4.dD k, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  funext ⟨d, hd⟩
  obtain ⟨l, rfl⟩ := K4.mem_D hd
  by_cases hl : l = k
  · subst hl
    have : K4.memT (v + K4.dD l) := hk
    simp [K4.c, this]
  · have h1 : ¬ K4.memT (v + K4.dD l) := fun h => hl (hu l h)
    have h2 : K4.dD l ≠ K4.dD k := fun h => hl (K4.dD_inj h)
    simp [K4.c, h1, h2]

theorem K4.complexity :
    (Set.range (fun (v : ℤ × ℤ) (d : {x : ℤ × ℤ // x ∈ K4.D}) =>
      K4.c (v + d.val))).ncard ≤ K4.D.card := by
  let g : ℤ × ℤ → ({x : ℤ × ℤ // x ∈ K4.D} → Fin 2) := fun e d => if d.val = e then 1 else 0
  have hsub : Set.range (fun (v : ℤ × ℤ) (d : {x : ℤ × ℤ // x ∈ K4.D}) => K4.c (v + d.val)) ⊆
      g '' (K4.D : Set (ℤ × ℤ)) := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨e, he, h⟩ := K4.pattern v
    exact ⟨e, he, h.symm⟩
  calc _ ≤ (g '' (K4.D : Set (ℤ × ℤ))).ncard :=
        Set.ncard_le_ncard hsub ((K4.D.finite_toSet).image g)
    _ ≤ (K4.D : Set (ℤ × ℤ)).ncard := Set.ncard_image_le K4.D.finite_toSet
    _ = K4.D.card := Set.ncard_coe_finset _

theorem K4.c_ne {x y : ℤ × ℤ} (hx : K4.memT x) (hy : ¬ K4.memT y) : K4.c x ≠ K4.c y := by
  simp [K4.c, hx, hy]

theorem K4.aperiodic : ∀ v : ℤ × ℤ, v ≠ 0 → ∃ x : ℤ × ℤ, K4.c (x + v) ≠ K4.c x := by
  rintro ⟨m, n⟩ hv
  have hv' : ¬ (m = 0 ∧ n = 0) := fun h => hv (by simp [h.1, h.2])
  by_cases hn : n % 4 = 0
  · by_cases hm : m % 6 = 0
    · by_cases hn0 : n = 0
      · refine ⟨(0, 2), (K4.c_ne ?_ ?_).symm⟩
        · simp only [K4.memT]; omega
        · simp only [K4.memT, Prod.mk_add_mk]; omega
      · refine ⟨(4, 0), (K4.c_ne ?_ ?_).symm⟩
        · simp only [K4.memT]; omega
        · simp only [K4.memT, Prod.mk_add_mk]; omega
    · obtain ⟨Y, hY1, hY2, hY3⟩ : ∃ Y : ℤ, 4 ≤ Y ∧ 4 ≤ Y + n ∧ Y % 4 = 0 := by
        by_cases hn0 : 0 ≤ n
        · exact ⟨4, by omega, by omega, by omega⟩
        · exact ⟨4 - 4 * n, by omega, by omega, by omega⟩
      obtain ⟨X, hX1, hX2, hX3, hX4⟩ : ∃ X : ℤ, 3 ≤ X ∧ 3 ≤ X + m ∧
          (X % 6 = 0 ∨ X % 6 = 2) ∧ ((X + m) % 6 = 3 ∨ (X + m) % 6 = 4 ∨ (X + m) % 6 = 5) := by
        rcases (show m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 by omega)
          with h | h | h | h | h <;> rcases le_or_gt 0 m with h0 | h0
        · exact ⟨8, by omega, by omega, by omega, by omega⟩
        · exact ⟨6 * (1 - m) + 2, by omega, by omega, by omega, by omega⟩
        · exact ⟨8, by omega, by omega, by omega, by omega⟩
        · exact ⟨6 * (1 - m) + 2, by omega, by omega, by omega, by omega⟩
        · exact ⟨6, by omega, by omega, by omega, by omega⟩
        · exact ⟨6 * (1 - m), by omega, by omega, by omega, by omega⟩
        · exact ⟨6, by omega, by omega, by omega, by omega⟩
        · exact ⟨6 * (1 - m), by omega, by omega, by omega, by omega⟩
        · exact ⟨6, by omega, by omega, by omega, by omega⟩
        · exact ⟨6 * (1 - m), by omega, by omega, by omega, by omega⟩
      refine ⟨(X, Y), (K4.c_ne ?_ ?_).symm⟩
      · simp only [K4.memT]; omega
      · simp only [K4.memT, Prod.mk_add_mk]; omega
  · by_cases hm0 : 0 ≤ m
    · refine ⟨(6, 0), (K4.c_ne ?_ ?_).symm⟩
      · simp only [K4.memT]; omega
      · simp only [K4.memT, Prod.mk_add_mk]; omega
    · refine ⟨(6 - 6 * m, 0), (K4.c_ne ?_ ?_).symm⟩
      · simp only [K4.memT]; omega
      · simp only [K4.memT, Prod.mk_add_mk]; omega

theorem wishpool_solution : wishpool_target_prop :=
  ⟨2, K4.D, K4.c, K4.hull, K4.span, K4.D_card ▸ K4.complexity, K4.aperiodic⟩
