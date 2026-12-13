import NatCertificate

private theorem witnessPoints :
    intSortedPoints (63 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 95095760760 =
      [0, 0, 14083949880, 19903763880, 29797447680, 31426995600, 36082846800, 45045360360, 48537248760, 49701211560, 54939044160, 57266969760, 61108047000, 62272009800, 63552368880, 64599935400, 95677742160, 95677742160, 123030867960, 137929591800, 139675536000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 63 8 95095760760 = 31077806760 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 63 8 0 31077806760 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 63 8 1 31077806760 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 63 8 2 31077806760 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 63 8 3 31077806760 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 63 8 4 31077806760 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 63 8 5 31077806760 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 63 8 6 31077806760 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 63 8 7 31077806760 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 63 8 8 31077806760 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 63 8 9 31077806760 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 63 8 10 31077806760 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 63 8 11 31077806760 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 63 8 12 31077806760 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 63 8 13 31077806760 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 63 8 14 31077806760 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 63 8 15 31077806760 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 63 8 16 31077806760 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 63 8 17 31077806760 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 63 8 18 31077806760 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 63 8 19 31077806760 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 63 8 20 31077806760 = true := by
  decide +kernel

theorem exactSample_63_8 :
    ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((31077806760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 63 8 (by decide) 31077806760 95095760760 ?_ witnessGap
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
