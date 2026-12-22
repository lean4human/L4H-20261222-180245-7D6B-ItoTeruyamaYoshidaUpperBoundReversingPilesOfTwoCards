import Target

abbrev ItBoard := ℕ → ℕ × ℕ

def itStart (n : ℕ) : ItBoard := fun j => (n+1-j,n+1-j)

def itGoal : ItBoard := fun j => (j,j)

/-- Ordered tuples present the two cards in each pile. Both coordinates
    are retained to follow the identities of cards with the same label. -/
def pairCards {n : ℕ} (p : ItBoard) (h : 0 < n) : PilePosition n :=
  fun i => {⟨min (n-(p (i.val+1)).1) (n-1), by
    have := Nat.min_le_right (n-(p (i.val+1)).1) (n-1)
    omega⟩, ⟨min (n-(p (i.val+1)).2) (n-1), by
    have := Nat.min_le_right (n-(p (i.val+1)).2) (n-1)
    omega⟩}

def itValid (n : ℕ) (p : ItBoard) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → 1 ≤ (p i).1 ∧ (p i).1 ≤ n ∧ 1 ≤ (p i).2 ∧ (p i).2 ≤ n

-- The direct wave is easier to express by maintaining one moving card
-- at the right coordinate and shifting the left coordinate of each later pile.
def itRightWave (p : ItBoard) (a b : ℕ) : ItBoard := fun i =>
  if a=b then p i
  else if i=a then ((p (a+1)).1,(p a).1)
  else if i=b then ((p b).2,(p a).2)
  else if a < i ∧ i < b then ((p (i+1)).1,(p i).2)
  else p i

theorem itRightWave_same (p : ItBoard) (a : ℕ) :
    itRightWave p a a = p := by
  funext i
  exact ite_eq_left rfl

theorem itRightWave_composition {p : ItBoard} {a b : ℕ} (hab : a < b) :
    itRightWave (itRightWave p a (a+1)) (a+1) b = itRightWave p a b := by
  by_cases hb : a+1=b
  · subst b
    rw [itRightWave_same]
  have hgap : a+1 < b := by omega
  have hne : a ≠ b := by omega
  have hns : a+1 ≠ b := by omega
  funext i
  by_cases h₀ : i = a
  · subst i
    simp (disch := omega) only [itRightWave, ite_eq_left, ite_eq_right]
  by_cases h₁ : i = a+1
  · subst i
    simp (disch := omega) only [itRightWave, ite_eq_left, ite_eq_right, ite_true]
  by_cases h₂ : i = b
  · subst i
    simp (disch := omega) only [itRightWave, ite_eq_left, ite_eq_right]
  by_cases hi : a < i ∧ i < b
  · simp (disch := omega) only [itRightWave, ite_eq_left, ite_eq_right]
  · simp (disch := omega) only [itRightWave, ite_eq_left, ite_eq_right]
