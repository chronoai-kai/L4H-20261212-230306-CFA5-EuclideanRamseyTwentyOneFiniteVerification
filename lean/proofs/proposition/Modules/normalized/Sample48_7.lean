import NatCertificate

private theorem witnessPoints :
    intSortedPoints (48 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 23279256000 =
      [0, 0, 25141596480, 25141596480, 27236729520, 27236729520, 44696171520, 44696171520, 51214363200, 58663725120, 58663725120, 66345879600, 66345879600, 86831624880, 86831624880, 92418646320, 92418646320, 104291066880, 104291066880, 105455029680, 105455029680] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 48 7 23279256000 = 25141596480 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 48 7 0 25141596480 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 48 7 1 25141596480 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 48 7 2 25141596480 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 48 7 3 25141596480 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 48 7 4 25141596480 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 48 7 5 25141596480 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 48 7 6 25141596480 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 48 7 7 25141596480 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 48 7 8 25141596480 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 48 7 9 25141596480 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 48 7 10 25141596480 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 48 7 11 25141596480 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 48 7 12 25141596480 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 48 7 13 25141596480 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 48 7 14 25141596480 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 48 7 15 25141596480 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 48 7 16 25141596480 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 48 7 17 25141596480 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 48 7 18 25141596480 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 48 7 19 25141596480 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 48 7 20 25141596480 = true := by
  decide +kernel

theorem exactSample_48_7 :
    ramseyMaxGap ((48 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((25141596480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 48 7 (by decide) 25141596480 23279256000 ?_ witnessGap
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
