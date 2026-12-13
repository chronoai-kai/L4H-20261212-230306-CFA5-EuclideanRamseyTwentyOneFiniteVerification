import NatCertificate

private theorem witnessPoints :
    intSortedPoints (44 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 20951330400 =
      [0, 0, 1163962800, 1163962800, 24443218800, 24443218800, 29099070000, 37246809600, 37246809600, 38410772400, 38410772400, 43066623600, 55870214400, 65181916800, 65181916800, 71001730800, 80313433200, 83805321600, 83805321600, 93117024000, 93117024000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 44 5 20951330400 = 23279256000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 44 5 0 23279256000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 44 5 1 23279256000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 44 5 2 23279256000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 44 5 3 23279256000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 44 5 4 23279256000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 44 5 5 23279256000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 44 5 6 23279256000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 44 5 7 23279256000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 44 5 8 23279256000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 44 5 9 23279256000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 44 5 10 23279256000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 44 5 11 23279256000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 44 5 12 23279256000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 44 5 13 23279256000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 44 5 14 23279256000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 44 5 15 23279256000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 44 5 16 23279256000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 44 5 17 23279256000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 44 5 18 23279256000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 44 5 19 23279256000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 44 5 20 23279256000 = true := by
  decide +kernel

theorem exactSample_44_5 :
    ramseyMaxGap ((44 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((23279256000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 44 5 (by decide) 23279256000 20951330400 ?_ witnessGap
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
