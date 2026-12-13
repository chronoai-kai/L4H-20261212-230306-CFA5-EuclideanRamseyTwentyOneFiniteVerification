import NatCertificate

private theorem witnessPoints :
    intSortedPoints (41 * maximumGapScale : ℕ) 21
      (99 * (maximumGapScale / 10) : ℕ) 59362102800 =
      [0, 1396755360, 10242872640, 13036383360, 22348085760, 32590958400, 54473459040, 54473459040, 54939044160, 60526065600, 61457235840, 61922820960, 73096863840, 75424789440, 77752715040, 80546225760, 81477396000, 89857928160, 91720268640, 92185853760, 93117024000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 41 99 59362102800 = 21882500640 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 41 99 0 21882500640 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 41 99 1 21882500640 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 41 99 2 21882500640 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 41 99 3 21882500640 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 41 99 4 21882500640 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 41 99 5 21882500640 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 41 99 6 21882500640 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 41 99 7 21882500640 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 41 99 8 21882500640 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 41 99 9 21882500640 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 41 99 10 21882500640 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 41 99 11 21882500640 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 41 99 12 21882500640 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 41 99 13 21882500640 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 41 99 14 21882500640 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 41 99 15 21882500640 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 41 99 16 21882500640 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 41 99 17 21882500640 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 41 99 18 21882500640 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 41 99 19 21882500640 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 41 99 20 21882500640 = true := by
  decide +kernel

theorem exactSample_41_99 :
    ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((99 : ℕ) : ℝ)/10) =
      ((21882500640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 41 99 (by decide) 21882500640 59362102800 ?_ witnessGap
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
