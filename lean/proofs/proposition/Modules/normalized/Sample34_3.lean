import NatCertificate

private theorem witnessPoints :
    intSortedPoints (34 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 20020160160 =
      [0, 698377680, 698377680, 11872420560, 11872420560, 12803590800, 13036383360, 17459442000, 17459442000, 32590958400, 32590958400, 36315639360, 40738698000, 46558512000, 46558512000, 54939044160, 54939044160, 57732554880, 58430932560, 63086783760, 67044257280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 34 3 20020160160 = 15131516400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 34 3 0 15131516400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 34 3 1 15131516400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 34 3 2 15131516400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 34 3 3 15131516400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 34 3 4 15131516400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 34 3 5 15131516400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 34 3 6 15131516400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 34 3 7 15131516400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 34 3 8 15131516400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 34 3 9 15131516400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 34 3 10 15131516400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 34 3 11 15131516400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 34 3 12 15131516400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 34 3 13 15131516400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 34 3 14 15131516400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 34 3 15 15131516400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 34 3 16 15131516400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 34 3 17 15131516400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 34 3 18 15131516400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 34 3 19 15131516400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 34 3 20 15131516400 = true := by
  decide +kernel

theorem exactSample_34_3 :
    ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((15131516400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 34 3 (by decide) 15131516400 20020160160 ?_ witnessGap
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
