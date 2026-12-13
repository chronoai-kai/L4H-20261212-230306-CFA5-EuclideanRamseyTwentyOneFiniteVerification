import NatCertificate

private theorem witnessPoints :
    intSortedPoints (13 * maximumGapScale : ℕ) 21
      (21 * (maximumGapScale / 10) : ℕ) 7682154480 =
      [0, 0, 2793510720, 9311702400, 9311702400, 9311702400, 12105213120, 12105213120, 17692234560, 17692234560, 19088989920, 19088989920, 20020160160, 20020160160, 20951330400, 20951330400, 23744841120, 23744841120, 25607181600, 25607181600, 26072766720] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 13 21 7682154480 = 6518191680 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 13 21 0 6518191680 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 13 21 1 6518191680 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 13 21 2 6518191680 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 13 21 3 6518191680 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 13 21 4 6518191680 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 13 21 5 6518191680 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 13 21 6 6518191680 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 13 21 7 6518191680 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 13 21 8 6518191680 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 13 21 9 6518191680 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 13 21 10 6518191680 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 13 21 11 6518191680 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 13 21 12 6518191680 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 13 21 13 6518191680 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 13 21 14 6518191680 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 13 21 15 6518191680 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 13 21 16 6518191680 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 13 21 17 6518191680 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 13 21 18 6518191680 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 13 21 19 6518191680 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 13 21 20 6518191680 = true := by
  decide +kernel

theorem exactSample_13_21 :
    ramseyMaxGap ((13 : ℕ) : ℝ) 21 (((21 : ℕ) : ℝ)/10) =
      ((6518191680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 13 21 (by decide) 6518191680 7682154480 ?_ witnessGap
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
