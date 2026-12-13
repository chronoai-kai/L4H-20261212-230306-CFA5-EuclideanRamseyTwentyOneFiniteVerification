import NatCertificate

private theorem witnessPoints :
    intSortedPoints (46 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 30263032800 =
      [0, 0, 4655851200, 4655851200, 5819814000, 5819814000, 9311702400, 33754921200, 33754921200, 41902660800, 41902660800, 52378326000, 52378326000, 61690028400, 61690028400, 74493619200, 74493619200, 75657582000, 75657582000, 97772875200, 97772875200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 46 5 30263032800 = 24443218800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 46 5 0 24443218800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 46 5 1 24443218800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 46 5 2 24443218800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 46 5 3 24443218800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 46 5 4 24443218800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 46 5 5 24443218800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 46 5 6 24443218800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 46 5 7 24443218800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 46 5 8 24443218800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 46 5 9 24443218800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 46 5 10 24443218800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 46 5 11 24443218800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 46 5 12 24443218800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 46 5 13 24443218800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 46 5 14 24443218800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 46 5 15 24443218800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 46 5 16 24443218800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 46 5 17 24443218800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 46 5 18 24443218800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 46 5 19 24443218800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 46 5 20 24443218800 = true := by
  decide +kernel

theorem exactSample_46_5 :
    ramseyMaxGap ((46 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((24443218800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 46 5 (by decide) 24443218800 30263032800 ?_ witnessGap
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
