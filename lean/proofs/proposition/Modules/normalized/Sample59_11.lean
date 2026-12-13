import NatCertificate

private theorem witnessPoints :
    intSortedPoints (59 * maximumGapScale : ℕ) 21
      (11 * (maximumGapScale / 10) : ℕ) 78451092720 =
      [0, 12105213120, 12105213120, 16295479200, 16295479200, 32590958400, 32590958400, 47955267360, 47955267360, 56335799520, 57266969760, 57266969760, 58198140000, 58198140000, 63319576320, 63319576320, 93117024000, 93117024000, 107550162720, 123845641920, 123845641920] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 59 11 78451092720 = 29797447680 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 59 11 0 29797447680 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 59 11 1 29797447680 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 59 11 2 29797447680 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 59 11 3 29797447680 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 59 11 4 29797447680 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 59 11 5 29797447680 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 59 11 6 29797447680 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 59 11 7 29797447680 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 59 11 8 29797447680 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 59 11 9 29797447680 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 59 11 10 29797447680 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 59 11 11 29797447680 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 59 11 12 29797447680 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 59 11 13 29797447680 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 59 11 14 29797447680 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 59 11 15 29797447680 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 59 11 16 29797447680 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 59 11 17 29797447680 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 59 11 18 29797447680 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 59 11 19 29797447680 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 59 11 20 29797447680 = true := by
  decide +kernel

theorem exactSample_59_11 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((29797447680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 59 11 (by decide) 29797447680 78451092720 ?_ witnessGap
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
