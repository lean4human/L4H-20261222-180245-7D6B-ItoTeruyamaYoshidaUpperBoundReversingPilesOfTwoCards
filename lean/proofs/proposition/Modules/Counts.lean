import Target

theorem ito_even_count {m s : ℕ} (hs : 3*s < 2*m^2) :
    3*(m*m + s + m*m) < 2*(2*m)^2 := by
  nlinarith

theorem ito_odd_count {m s : ℕ} (hm : 2 ≤ m) (hs : 3*s < 2*m^2)
    (hsmin : m-1 ≤ s) :
    3*((m-1)*m + (s-(m-1)) + (m-1)*m) < 2*(2*m-1)^2 := by
  have hsum : (s-(m-1)) + (m-1) = s := Nat.sub_add_cancel hsmin
  have hm' : 1 ≤ m := by omega
  have hn' : 1 ≤ 2*m := by omega
  zify [hm',hn'] at hsum hs ⊢
  nlinarith

theorem ito_even_count_first_wave {m s : ℕ} (hm : 1 ≤ m) :
    2*m-1 ≤ m*m+s+m*m := by
  have hsq : m ≤ m*m := by simpa using Nat.mul_le_mul_left m hm
  omega

theorem ito_odd_count_first_wave {m s : ℕ} (hm : 2 ≤ m) :
    2*m-2 ≤ (m-1)*m + (s-(m-1)) + (m-1)*m := by
  have hm' : 1 ≤ m := by omega
  have hn' : 2 ≤ 2*m := by omega
  zify [hm',hn'] at hm ⊢
  nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-1 by omega) (show 0 ≤ (m : ℤ)-1 by omega)]
