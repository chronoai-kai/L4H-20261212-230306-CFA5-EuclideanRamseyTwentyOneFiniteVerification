import NatCertificate

private theorem witnessPoints :
    intSortedPoints (31 * maximumGapScale : ℕ) 21
      (46 * (maximumGapScale / 10) : ℕ) 13036383360 =
      [0, 0, 2327925600, 3259095840, 3259095840, 4190266080, 4190266080, 8846117280, 8846117280, 25607181600, 25607181600, 27935107200, 27935107200, 33522128640, 33522128640, 41437075680, 41437075680, 48420852480, 48420852480, 65181916800, 65181916800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 31 46 13036383360 = 16761064320 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 31 46 0 16761064320 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 31 46 1 16761064320 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 31 46 2 16761064320 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 31 46 3 16761064320 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 31 46 4 16761064320 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 31 46 5 16761064320 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 31 46 6 16761064320 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 31 46 7 16761064320 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 31 46 8 16761064320 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 31 46 9 16761064320 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 31 46 10 16761064320 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 31 46 11 16761064320 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 31 46 12 16761064320 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 31 46 13 16761064320 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 31 46 14 16761064320 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 31 46 15 16761064320 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 31 46 16 16761064320 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 31 46 17 16761064320 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 31 46 18 16761064320 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 31 46 19 16761064320 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 31 46 20 16761064320 = true := by
  decide +kernel

theorem exactSample_31_46 :
    ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((46 : ℕ) : ℝ)/10) =
      ((16761064320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 31 46 (by decide) 16761064320 13036383360 ?_ witnessGap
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
