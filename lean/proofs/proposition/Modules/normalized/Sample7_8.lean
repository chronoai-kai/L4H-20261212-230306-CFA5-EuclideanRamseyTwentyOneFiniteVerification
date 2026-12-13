import NatCertificate

private theorem witnessPoints :
    intSortedPoints (7 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 465585120 =
      [0, 0, 931170240, 3259095840, 3259095840, 3259095840, 3259095840, 4655851200, 4655851200, 5121436320, 7449361920, 7449361920, 7914947040, 7914947040, 7914947040, 11639628000, 11639628000, 13967553600, 13967553600, 13967553600, 14433138720] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 7 8 465585120 = 3724680960 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 7 8 0 3724680960 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 7 8 1 3724680960 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 7 8 2 3724680960 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 7 8 3 3724680960 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 7 8 4 3724680960 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 7 8 5 3724680960 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 7 8 6 3724680960 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 7 8 7 3724680960 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 7 8 8 3724680960 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 7 8 9 3724680960 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 7 8 10 3724680960 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 7 8 11 3724680960 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 7 8 12 3724680960 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 7 8 13 3724680960 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 7 8 14 3724680960 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 7 8 15 3724680960 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 7 8 16 3724680960 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 7 8 17 3724680960 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 7 8 18 3724680960 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 7 8 19 3724680960 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 7 8 20 3724680960 = true := by
  decide +kernel

theorem exactSample_7_8 :
    ramseyMaxGap ((7 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((3724680960 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 7 8 (by decide) 3724680960 465585120 ?_ witnessGap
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
