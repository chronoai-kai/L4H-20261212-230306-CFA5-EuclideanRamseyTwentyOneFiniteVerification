import NatCertificate

private theorem witnessPoints :
    intSortedPoints (28 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 18623404800 =
      [0, 0, 1862340480, 1862340480, 3026303280, 3026303280, 4655851200, 19787367600, 19787367600, 25141596480, 25141596480, 30961410480, 30961410480, 36548431920, 36548431920, 44696171520, 44696171520, 45860134320, 45860134320, 58663725120, 58663725120] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 28 3 18623404800 = 15131516400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 28 3 0 15131516400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 28 3 1 15131516400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 28 3 2 15131516400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 28 3 3 15131516400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 28 3 4 15131516400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 28 3 5 15131516400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 28 3 6 15131516400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 28 3 7 15131516400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 28 3 8 15131516400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 28 3 9 15131516400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 28 3 10 15131516400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 28 3 11 15131516400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 28 3 12 15131516400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 28 3 13 15131516400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 28 3 14 15131516400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 28 3 15 15131516400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 28 3 16 15131516400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 28 3 17 15131516400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 28 3 18 15131516400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 28 3 19 15131516400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 28 3 20 15131516400 = true := by
  decide +kernel

theorem exactSample_28_3 :
    ramseyMaxGap ((28 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((15131516400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 28 3 (by decide) 15131516400 18623404800 ?_ witnessGap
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
