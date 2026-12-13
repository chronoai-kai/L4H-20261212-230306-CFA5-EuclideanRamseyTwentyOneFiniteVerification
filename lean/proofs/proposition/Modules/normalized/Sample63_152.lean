import NatCertificate

private theorem witnessPoints :
    intSortedPoints (63 * maximumGapScale : ℕ) 21
      (152 * (maximumGapScale / 10) : ℕ) 91953061200 =
      [0, 10941250320, 19321782480, 29797447680, 45394549200, 79615055520, 79615055520, 81011810880, 88461172800, 90090720720, 92651438880, 107550162720, 114533939520, 115697902320, 119422583280, 122216094000, 133390136880, 136882025280, 138977158320, 139675536000, 145029764880] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 63 152 91953061200 = 34220506320 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 63 152 0 34220506320 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 63 152 1 34220506320 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 63 152 2 34220506320 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 63 152 3 34220506320 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 63 152 4 34220506320 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 63 152 5 34220506320 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 63 152 6 34220506320 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 63 152 7 34220506320 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 63 152 8 34220506320 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 63 152 9 34220506320 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 63 152 10 34220506320 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 63 152 11 34220506320 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 63 152 12 34220506320 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 63 152 13 34220506320 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 63 152 14 34220506320 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 63 152 15 34220506320 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 63 152 16 34220506320 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 63 152 17 34220506320 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 63 152 18 34220506320 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 63 152 19 34220506320 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 63 152 20 34220506320 = true := by
  decide +kernel

theorem exactSample_63_152 :
    ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((152 : ℕ) : ℝ)/10) =
      ((34220506320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 63 152 (by decide) 34220506320 91953061200 ?_ witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
