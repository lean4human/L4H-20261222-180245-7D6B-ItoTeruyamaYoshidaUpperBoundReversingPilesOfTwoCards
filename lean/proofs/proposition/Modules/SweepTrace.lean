import FirstSweep
import LastSweep
import SwapTrace

/-- A step exchanges the right coordinate of a pile with the left coordinate
of its right neighbor. Equal labels are also permitted in this internal trace. -/
theorem firstSweep_trace {n p : ℕ} (hn : 2*p ≤ n) :
    ItoTrace (itIndexedSwap n) (p*(n-p)) (itStart n) (firstSweepBoard n p) := by
  induction p with
  | zero => rw [firstSweepBoard_zero,Nat.zero_mul]; exact ItoTrace.refl _
  | succ p ih =>
    have h := itWave_trace (p := firstSweepBoard n p) (a := p+1) (b := n-p)
      (by omega) (by omega : n-p ≤ n) (by omega)
    rw [firstSweepBoard_step (by omega : 2*(p+1) ≤ n)] at h
    have hp := (ih (by omega)).trans h
    rw [firstSweepCount_step n p (by omega)] at hp
    exact hp

theorem lastSweep_trace {n l : ℕ} (hn : l ≤ n) (hl : 1 ≤ l) :
    ItoTrace (itIndexedSwap n) ((l/2)*((l+1)/2)) (lastSweepBoard l) itGoal := by
  induction l,hl using Nat.le_induction with
  | base =>
    rw [lastSweepBoard_one]
    exact ItoTrace.refl _
  | succ m hm ih =>
    have h := itWave_trace (p := lastSweepBoard (m+1)) (a := (m+2)/2) (b := m+1)
      (by omega) hn (by omega)
    have hEq : (m+2)/2 = (m+1+1)/2 := by omega
    rw [hEq,lastSweepBoard_step (by omega : 2 ≤ m+1)] at h
    have hp := h.trans (show ItoTrace (itIndexedSwap n) ((m/2)*((m+1)/2)) (lastSweepBoard (m+1-1)) itGoal from by
      rw [Nat.add_sub_cancel]; exact ih (by omega))
    have hc := lastSweepCount_step (m+1) (by omega)
    simp only [Nat.add_sub_cancel] at hc
    rwa [hc] at hp
