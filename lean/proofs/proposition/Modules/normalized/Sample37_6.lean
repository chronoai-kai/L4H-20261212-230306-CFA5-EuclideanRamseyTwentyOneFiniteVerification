import NatCertificate

private theorem witnessPoints :
    intSortedPoints (37 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 15131516400 =
      [0, 0, 3259095840, 3259095840, 9078909840, 9078909840, 28167899760, 28167899760, 31194203040, 31194203040, 47955267360, 47955267360, 50283192960, 50283192960, 53542288800, 61690028400, 61690028400, 69604975440, 69604975440, 84038114160, 84038114160] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 37 6 15131516400 = 19088989920 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 37 6 0 19088989920 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 37 6 1 19088989920 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 37 6 2 19088989920 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 37 6 3 19088989920 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 37 6 4 19088989920 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 37 6 5 19088989920 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 37 6 6 19088989920 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 37 6 7 19088989920 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 37 6 8 19088989920 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 37 6 9 19088989920 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 37 6 10 19088989920 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 37 6 11 19088989920 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 37 6 12 19088989920 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 37 6 13 19088989920 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 37 6 14 19088989920 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 37 6 15 19088989920 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 37 6 16 19088989920 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 37 6 17 19088989920 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 37 6 18 19088989920 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 37 6 19 19088989920 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 37 6 20 19088989920 = true := by
  decide +kernel

theorem exactSample_37_6 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((19088989920 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 37 6 (by decide) 19088989920 15131516400 ?_ witnessGap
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
