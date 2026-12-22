import WaveBoard

def firstSweepBoard (n p : ℕ) : ItBoard :=
    fun i => if 1 ≤ i ∧ i ≤ p then (n+1-2*i,n+2-2*i)
      else if p < i ∧ i ≤ n-p then (n+1-i-p,n+1-i)
      else if n-p < i ∧ i ≤ n then (n+1-i,i)
      else itStart n i

theorem firstSweepBoard_zero (n : ℕ) :
    firstSweepBoard n 0 = itStart n := by
  funext i
  unfold firstSweepBoard itStart
  split_ifs <;> simp_all; omega

theorem firstSweepBoard_step {n p : ℕ} (hn : 2*(p+1) ≤ n) :
    itRightWave (firstSweepBoard n p) (p+1) (n-p) = firstSweepBoard n (p+1) := by
  funext i
  have hne : p+1 ≠ n-p := by omega
  unfold itRightWave firstSweepBoard itStart
  rw [ite_eq_right hne]
  by_cases h₁ : i=p+1
  · subst i
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    simp only [ite_true]
    exact Prod.ext (by omega) (by omega)
  by_cases h₂ : i=n-p
  · subst i
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    simp only [ite_true]
    exact Prod.ext (by omega) (by omega)
  by_cases h₃ : p+1 < i ∧ i < n-p
  · simp (disch := omega) only [ite_eq_left, ite_eq_right, h₃]
    simp (disch := omega) only [true_and,ite_eq_left,ite_true]
    exact Prod.ext (by omega) (by omega)
  · have hcase : i ≤ p ∨ n-p < i := by omega
    rcases hcase with hi | hi
    · by_cases hpos : 1 ≤ i
      · simp (disch := omega) only [ite_eq_left, ite_eq_right]
      · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · by_cases hbound : i ≤ n
      · simp (disch := omega) only [ite_eq_left, ite_eq_right]
      · simp (disch := omega) only [ite_eq_left, ite_eq_right]

theorem firstSweepBoard_cross {n p : ℕ} (hn : 2*(p+1) ≤ n)
    (j : ℕ) (hj : p+1 < j) (hjn : j ≤ n-p) :
    (firstSweepBoard n p (p+1)).2 ≠ (firstSweepBoard n p j).1 := by
  unfold firstSweepBoard
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  omega
