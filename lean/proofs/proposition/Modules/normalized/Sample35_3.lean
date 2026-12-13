import NatCertificate

private theorem witnessPoints :
    intSortedPoints (35 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 21184122960 =
      [0, 8380532160, 8380532160, 10708457760, 11639628000, 13967553600, 13967553600, 30263032800, 30263032800, 36315639360, 39574735200, 44230586400, 44230586400, 52611118560, 52611118560, 55404629280, 59594895360, 61922820960, 67044257280, 78683885280, 78683885280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 35 3 21184122960 = 16295479200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 35 3 0 16295479200 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 35 3 1 16295479200 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 35 3 2 16295479200 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 35 3 3 16295479200 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 35 3 4 16295479200 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 35 3 5 16295479200 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 35 3 6 16295479200 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 35 3 7 16295479200 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 35 3 8 16295479200 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 35 3 9 16295479200 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 35 3 10 16295479200 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 35 3 11 16295479200 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 35 3 12 16295479200 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 35 3 13 16295479200 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 35 3 14 16295479200 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 35 3 15 16295479200 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 35 3 16 16295479200 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 35 3 17 16295479200 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 35 3 18 16295479200 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 35 3 19 16295479200 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 35 3 20 16295479200 = true := by
  decide +kernel

theorem exactSample_35_3 :
    ramseyMaxGap ((35 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((16295479200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 35 3 (by decide) 16295479200 21184122960 ?_ witnessGap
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
