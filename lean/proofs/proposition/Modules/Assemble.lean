import Middle
import Counts

theorem firstSweep_afterFirst {n p : ℕ} (hp : 1 ≤ p) (hn : 2*p ≤ n) :
    ItPath n (p*(n-p)-(n-1)) (itRightWave (itStart n) 1 n) (firstSweepBoard n p) := by
  induction p,hp using Nat.le_induction with
  | base =>
    have h := firstSweepBoard_step (n := n) (p := 0) (by omega)
    rw [firstSweepBoard_zero] at h
    simp only [Nat.zero_add,Nat.sub_zero] at h
    rw [h]
    simp
    exact ItPath.refl _
  | succ p hp ih =>
    have h := itWave_trace (p := firstSweepBoard n p) (a := p+1) (b := n-p)
      (by omega) (by omega : n-p ≤ n) (by omega)
    rw [firstSweepBoard_step (by omega : 2*(p+1) ≤ n)] at h
    have ht := (ih (by omega)).trans h.toPath
    have he := firstSweepCount_step n p (by omega)
    have hlarge : n-1 ≤ p*(n-p) := by
      have h₁ : 0 ≤ (p : ℤ)-1 := by omega
      have h₂ : 0 ≤ (n : ℤ)-p-1 := by omega
      have hp' : p ≤ n := by omega
      have hn' : 1 ≤ n := by omega
      zify [hp',hn']
      nlinarith [mul_nonneg h₁ h₂]
    have hcount : p*(n-p)-(n-1)+(n-p-(p+1)) = (p+1)*(n-(p+1))-(n-1) := by omega
    rwa [hcount] at ht

theorem fullPath_from_tail {n k : ℕ} (hn : 1 ≤ n) (hk : n-1 ≤ k)
    (h : ItPath n (k-(n-1)) (itRightWave (itStart n) 1 n) itGoal) :
    ItPath n k (itStart n) itGoal := by
  have hfirst := itWave_trace (p := itStart n) (a := 1) (b := n) le_rfl le_rfl hn
  have ht := hfirst.toPath.trans h
  simpa only [Nat.add_sub_of_le hk] using ht

theorem itoConstruction (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, n-1 ≤ k ∧ 3*k < 2*n^2 ∧
      ItPath n (k-(n-1)) (itRightWave (itStart n) 1 n) itGoal := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n=1
    · subst n
      refine ⟨0,by norm_num,by norm_num,?_⟩
      rw [itRightWave_same]
      apply ItPath.reorder _ (ItPath.refl itGoal)
      intro i hi hin
      have e : i = 1 := by omega
      subst i
      exact Or.inl rfl
    have hn2 : 2 ≤ n := by omega
    by_cases hpar : n%2=0
    · let m := n/2
      have he : n=2*m := by dsimp [m]; omega
      have hmlt : m < n := by omega
      have hm : 1 ≤ m := by omega
      obtain ⟨s,hsmin,hsbound,hs⟩ := ih m hmlt hm
      have hfull := fullPath_from_tail hm hsmin hs
      have hmid := evenMiddle hm hfull
      have hstart := firstSweep_afterFirst (n := 2*m) (p := m) hm le_rfl
      have heq : 2*m-m=m := by omega
      rw [heq] at hstart
      have hend := (lastSweep_trace (n := 2*m) (l := 2*m) le_rfl (by omega)).toPath
      have hc : (2*m)/2*((2*m+1)/2) = m*m := by
        rw [show (2*m)/2=m by omega,show (2*m+1)/2=m by omega]
      rw [hc] at hend
      have htot := (hstart.trans hmid).trans hend
      have hlarge : 2*m-1 ≤ m*m := by
        have hsquare := sq_nonneg ((m : ℤ)-1)
        have hm' : 1 ≤ 2*m := by omega
        zify [hm']; nlinarith
      rw [show m*m-(2*m-1)+s+m*m = m*m+s+m*m-(2*m-1) by omega] at htot
      rw [he]
      exact ⟨m*m+s+m*m,ito_even_count_first_wave hm,ito_even_count hsbound,htot⟩
    · let m := (n+1)/2
      have he : n=2*m-1 := by dsimp [m]; omega
      have hm : 2 ≤ m := by omega
      obtain ⟨s,hsmin,hsbound,hs⟩ := ih m (by omega) (by omega)
      have hmid := oddMiddle hm hs
      have hstart := firstSweep_afterFirst (n := 2*m-1) (p := m-1) (by omega) (by omega)
      have heq : 2*m-1-(m-1)=m := by omega
      rw [heq] at hstart
      have hend := (lastSweep_trace (n := 2*m-1) (l := 2*m-1) le_rfl (by omega)).toPath
      have hc : ((2*m-1)/2)*((2*m-1+1)/2)=(m-1)*m := by
        rw [show (2*m-1)/2=m-1 by omega,show (2*m-1+1)/2=m by omega]
      rw [hc] at hend
      have htot := (hstart.trans hmid).trans hend
      have hlarge : 2*m-1-1 ≤ (m-1)*m := by
        have h₁ := Nat.mul_le_mul_left (m-1) hm
        have h₂ : (m-1)*2 = 2*m-1-1 := by omega
        omega
      rw [show (m-1)*m-(2*m-1-1)+(s-(m-1))+(m-1)*m =
        (m-1)*m+(s-(m-1))+(m-1)*m-(2*m-1-1) by omega] at htot
      rw [he]
      exact ⟨(m-1)*m+(s-(m-1))+(m-1)*m,by simpa using ito_odd_count_first_wave (s := s) hm,
        ito_odd_count hm hsbound hsmin,htot⟩
