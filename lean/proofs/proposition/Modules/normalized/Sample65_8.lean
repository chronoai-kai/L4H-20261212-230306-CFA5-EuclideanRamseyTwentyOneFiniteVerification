import NatCertificate

private theorem witnessPoints :
    intSortedPoints (65 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 27602546400 =
      [0, 5121436320, 5853070080, 11107530720, 13768017120, 18157819680, 51746460480, 51746460480, 54672995520, 64849356000, 69970792320, 74826180000, 76289447520, 83007175680, 88660709280, 110277161280, 113935330080, 118059084000, 121850277120, 140806242720, 143001144000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 65 8 27602546400 = 33588640800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 65 8 0 33588640800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 65 8 1 33588640800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 65 8 2 33588640800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 65 8 3 33588640800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 65 8 4 33588640800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 65 8 5 33588640800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 65 8 6 33588640800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 65 8 7 33588640800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 65 8 8 33588640800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 65 8 9 33588640800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 65 8 10 33588640800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 65 8 11 33588640800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 65 8 12 33588640800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 65 8 13 33588640800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 65 8 14 33588640800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 65 8 15 33588640800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 65 8 16 33588640800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 65 8 17 33588640800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 65 8 18 33588640800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 65 8 19 33588640800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 65 8 20 33588640800 = true := by
  decide +kernel

theorem exactSample_65_8 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((33588640800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 65 8 (by decide) 33588640800 27602546400 ?_ witnessGap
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
