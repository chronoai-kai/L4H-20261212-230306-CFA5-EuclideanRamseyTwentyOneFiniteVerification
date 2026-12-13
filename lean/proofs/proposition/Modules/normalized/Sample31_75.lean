import NatCertificate

private theorem witnessPoints :
    intSortedPoints (31 * maximumGapScale : ℕ) 21
      (75 * (maximumGapScale / 10) : ℕ) 11639628000 =
      [0, 0, 1163962800, 1163962800, 10475665200, 10475665200, 13967553600, 16295479200, 16295479200, 23279256000, 23279256000, 24443218800, 24443218800, 34918884000, 34918884000, 43066623600, 43066623600, 51214363200, 51214363200, 68673805200, 68673805200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 31 75 11639628000 = 17459442000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 31 75 0 17459442000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 31 75 1 17459442000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 31 75 2 17459442000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 31 75 3 17459442000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 31 75 4 17459442000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 31 75 5 17459442000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 31 75 6 17459442000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 31 75 7 17459442000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 31 75 8 17459442000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 31 75 9 17459442000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 31 75 10 17459442000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 31 75 11 17459442000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 31 75 12 17459442000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 31 75 13 17459442000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 31 75 14 17459442000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 31 75 15 17459442000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 31 75 16 17459442000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 31 75 17 17459442000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 31 75 18 17459442000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 31 75 19 17459442000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 31 75 20 17459442000 = true := by
  decide +kernel

theorem exactSample_31_75 :
    ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((75 : ℕ) : ℝ)/10) =
      ((17459442000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 31 75 (by decide) 17459442000 11639628000 ?_ witnessGap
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
