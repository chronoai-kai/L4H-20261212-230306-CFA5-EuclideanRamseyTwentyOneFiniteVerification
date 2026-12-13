import NatCertificate

private theorem witnessPoints :
    intSortedPoints (44 * maximumGapScale : ℕ) 21
      (53 * (maximumGapScale / 10) : ℕ) 60526065600 =
      [0, 0, 3491888400, 3491888400, 4655851200, 12105213120, 12105213120, 14665931280, 14665931280, 29564655120, 29564655120, 34453298880, 34453298880, 57732554880, 57732554880, 72631278720, 72631278720, 94746571920, 94746571920, 98471252880, 98471252880] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 44 53 60526065600 = 23279256000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 44 53 0 23279256000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 44 53 1 23279256000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 44 53 2 23279256000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 44 53 3 23279256000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 44 53 4 23279256000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 44 53 5 23279256000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 44 53 6 23279256000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 44 53 7 23279256000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 44 53 8 23279256000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 44 53 9 23279256000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 44 53 10 23279256000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 44 53 11 23279256000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 44 53 12 23279256000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 44 53 13 23279256000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 44 53 14 23279256000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 44 53 15 23279256000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 44 53 16 23279256000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 44 53 17 23279256000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 44 53 18 23279256000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 44 53 19 23279256000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 44 53 20 23279256000 = true := by
  decide +kernel

theorem exactSample_44_53 :
    ramseyMaxGap ((44 : ℕ) : ℝ) 21 (((53 : ℕ) : ℝ)/10) =
      ((23279256000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 44 53 (by decide) 23279256000 60526065600 ?_ witnessGap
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
