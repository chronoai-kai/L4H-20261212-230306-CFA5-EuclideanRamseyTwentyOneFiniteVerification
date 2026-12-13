import NatCertificate

private theorem witnessPoints :
    intSortedPoints (58 * maximumGapScale : ℕ) 21
      (93 * (maximumGapScale / 10) : ℕ) 82408566240 =
      [0, 3724680960, 8380532160, 18623404800, 25141596480, 30961410480, 38410772400, 70070560560, 70070560560, 76355959680, 79149470400, 88461172800, 98005667760, 103592689200, 115465109760, 116396280000, 117560242800, 119422583280, 126871945200, 130596626160, 134088514560] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 58 93 82408566240 = 31659788160 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 58 93 0 31659788160 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 58 93 1 31659788160 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 58 93 2 31659788160 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 58 93 3 31659788160 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 58 93 4 31659788160 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 58 93 5 31659788160 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 58 93 6 31659788160 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 58 93 7 31659788160 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 58 93 8 31659788160 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 58 93 9 31659788160 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 58 93 10 31659788160 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 58 93 11 31659788160 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 58 93 12 31659788160 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 58 93 13 31659788160 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 58 93 14 31659788160 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 58 93 15 31659788160 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 58 93 16 31659788160 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 58 93 17 31659788160 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 58 93 18 31659788160 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 58 93 19 31659788160 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 58 93 20 31659788160 = true := by
  decide +kernel

theorem exactSample_58_93 :
    ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((93 : ℕ) : ℝ)/10) =
      ((31659788160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 58 93 (by decide) 31659788160 82408566240 ?_ witnessGap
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
