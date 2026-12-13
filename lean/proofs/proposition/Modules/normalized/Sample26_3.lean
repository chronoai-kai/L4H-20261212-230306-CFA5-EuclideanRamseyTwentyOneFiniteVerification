import NatCertificate

private theorem witnessPoints :
    intSortedPoints (26 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 12105213120 =
      [0, 931170240, 2095133040, 2095133040, 16062686640, 16062686640, 17925027120, 23279256000, 23279256000, 24443218800, 24443218800, 27236729520, 33522128640, 40040320320, 40040320320, 43066623600, 47722474800, 51214363200, 51214363200, 56801384640, 56801384640] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 26 3 12105213120 = 13967553600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 26 3 0 13967553600 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 26 3 1 13967553600 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 26 3 2 13967553600 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 26 3 3 13967553600 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 26 3 4 13967553600 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 26 3 5 13967553600 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 26 3 6 13967553600 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 26 3 7 13967553600 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 26 3 8 13967553600 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 26 3 9 13967553600 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 26 3 10 13967553600 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 26 3 11 13967553600 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 26 3 12 13967553600 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 26 3 13 13967553600 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 26 3 14 13967553600 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 26 3 15 13967553600 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 26 3 16 13967553600 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 26 3 17 13967553600 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 26 3 18 13967553600 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 26 3 19 13967553600 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 26 3 20 13967553600 = true := by
  decide +kernel

theorem exactSample_26_3 :
    ramseyMaxGap ((26 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((13967553600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 26 3 (by decide) 13967553600 12105213120 ?_ witnessGap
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
