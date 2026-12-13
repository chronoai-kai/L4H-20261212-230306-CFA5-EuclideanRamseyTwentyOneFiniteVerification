import NatCertificate

private theorem witnessPoints :
    intSortedPoints (60 * maximumGapScale : ℕ) 21
      (97 * (maximumGapScale / 10) : ℕ) 84503699280 =
      [0, 20020160160, 20020160160, 32590958400, 32590958400, 64250746560, 64250746560, 76821544800, 76821544800, 101963141280, 101963141280, 109412503200, 109412503200, 113602769280, 113602769280, 117793035360, 117793035360, 130363833600, 130363833600, 138744365760, 138744365760] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 60 97 84503699280 = 31659788160 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 60 97 0 31659788160 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 60 97 1 31659788160 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 60 97 2 31659788160 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 60 97 3 31659788160 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 60 97 4 31659788160 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 60 97 5 31659788160 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 60 97 6 31659788160 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 60 97 7 31659788160 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 60 97 8 31659788160 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 60 97 9 31659788160 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 60 97 10 31659788160 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 60 97 11 31659788160 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 60 97 12 31659788160 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 60 97 13 31659788160 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 60 97 14 31659788160 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 60 97 15 31659788160 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 60 97 16 31659788160 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 60 97 17 31659788160 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 60 97 18 31659788160 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 60 97 19 31659788160 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 60 97 20 31659788160 = true := by
  decide +kernel

theorem exactSample_60_97 :
    ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((97 : ℕ) : ℝ)/10) =
      ((31659788160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 60 97 (by decide) 31659788160 84503699280 ?_ witnessGap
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
