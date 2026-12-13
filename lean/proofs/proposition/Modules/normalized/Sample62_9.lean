import NatCertificate

private theorem witnessPoints :
    intSortedPoints (62 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 30263032800 =
      [0, 0, 31659788160, 31659788160, 34686091440, 34686091440, 56801384640, 56801384640, 65181916800, 75424789440, 75424789440, 84969284400, 84969284400, 111973221360, 111973221360, 118491413040, 118491413040, 134088514560, 134088514560, 135252477360, 135252477360] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 62 9 30263032800 = 31659788160 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 62 9 0 31659788160 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 62 9 1 31659788160 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 62 9 2 31659788160 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 62 9 3 31659788160 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 62 9 4 31659788160 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 62 9 5 31659788160 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 62 9 6 31659788160 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 62 9 7 31659788160 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 62 9 8 31659788160 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 62 9 9 31659788160 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 62 9 10 31659788160 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 62 9 11 31659788160 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 62 9 12 31659788160 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 62 9 13 31659788160 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 62 9 14 31659788160 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 62 9 15 31659788160 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 62 9 16 31659788160 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 62 9 17 31659788160 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 62 9 18 31659788160 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 62 9 19 31659788160 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 62 9 20 31659788160 = true := by
  decide +kernel

theorem exactSample_62_9 :
    ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((31659788160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 62 9 (by decide) 31659788160 30263032800 ?_ witnessGap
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
