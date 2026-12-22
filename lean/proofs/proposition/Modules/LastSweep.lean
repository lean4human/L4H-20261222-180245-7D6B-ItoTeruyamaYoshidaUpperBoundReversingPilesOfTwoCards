import WaveBoard

def lastSweepBoard (l : ℕ) : ItBoard := fun j =>
  if 1 ≤ j ∧ 2*j ≤ l then (2*j-1,2*j)
  else if 1 ≤ j ∧ 2*j = l+1 then (j,l)
  else if 1 ≤ j ∧ j ≤ l then (l+1-j,j)
  else itGoal j

theorem lastSweepBoard_one : lastSweepBoard 1 = itGoal := by
  funext j
  unfold lastSweepBoard itGoal
  split_ifs <;> simp_all only [Prod.mk.injEq,true_and] <;> omega

theorem lastSweepBoard_step {l : ℕ} (hl : 2 ≤ l) :
    itRightWave (lastSweepBoard l) ((l+1)/2) l = lastSweepBoard (l-1) := by
  have hne : (l+1)/2 ≠ l := by omega
  funext j
  by_cases h₁ : j=(l+1)/2
  · subst j
    unfold itRightWave lastSweepBoard itGoal
    rw [ite_eq_right hne]
    by_cases hpar : l%2=0
    · simp (disch := omega) only [ite_eq_left,ite_eq_right,ite_true]
      try (exact Prod.ext (by omega) (by omega))
    · simp (disch := omega) only [ite_eq_left,ite_eq_right,ite_true]
      try (exact Prod.ext (by omega) (by omega))
  by_cases h₂ : j=l
  · subst j
    unfold itRightWave lastSweepBoard itGoal
    rw [ite_eq_right hne]
    by_cases hpar : l%2=0
    · simp (disch := omega) only [ite_eq_left,ite_eq_right,ite_true]
      try (exact Prod.ext (by omega) (by omega))
    · simp (disch := omega) only [ite_eq_left,ite_eq_right,ite_true]
  by_cases h₃ : (l+1)/2 < j ∧ j < l
  · unfold itRightWave lastSweepBoard itGoal
    simp (disch := omega) only [ite_eq_left,ite_eq_right]
    exact Prod.ext (by omega) (by omega)
  · unfold itRightWave lastSweepBoard itGoal
    by_cases hj : j < (l+1)/2
    · by_cases hp : 1 ≤ j
      · simp (disch := omega) only [ite_eq_left,ite_eq_right]
      · simp (disch := omega) only [ite_eq_left,ite_eq_right]
    · have h : l<j := by omega
      simp (disch := omega) only [ite_eq_left,ite_eq_right]

theorem lastSweepBoard_cross {l : ℕ} (hl : 2 ≤ l)
    (j : ℕ) (hj : (l+1)/2 < j) (hjl : j ≤ l) :
    (lastSweepBoard l ((l+1)/2)).2 ≠ (lastSweepBoard l j).1 := by
  unfold lastSweepBoard itGoal
  by_cases hpar : l%2=0 <;> simp (disch := omega) only [ite_eq_left,ite_eq_right] <;> omega
