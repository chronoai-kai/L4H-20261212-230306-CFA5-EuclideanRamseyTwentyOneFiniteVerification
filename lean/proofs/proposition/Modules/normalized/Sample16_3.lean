import NatCertificate

private theorem witnessPoints :
    intSortedPoints (16 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 21184122960 =
      [0, 3724680960, 3724680960, 4655851200, 4655851200, 9311702400, 9311702400, 13501968480, 13501968480, 15364308960, 15829894080, 15829894080, 16295479200, 16295479200, 17692234560, 17692234560, 25607181600, 25607181600, 29331862560, 33987713760, 33987713760] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 16 3 21184122960 = 7914947040 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 16 3 0 7914947040 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 16 3 1 7914947040 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 16 3 2 7914947040 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 16 3 3 7914947040 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 16 3 4 7914947040 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 16 3 5 7914947040 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 16 3 6 7914947040 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 16 3 7 7914947040 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 16 3 8 7914947040 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 16 3 9 7914947040 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 16 3 10 7914947040 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 16 3 11 7914947040 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 16 3 12 7914947040 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 16 3 13 7914947040 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 16 3 14 7914947040 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 16 3 15 7914947040 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 16 3 16 7914947040 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 16 3 17 7914947040 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 16 3 18 7914947040 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 16 3 19 7914947040 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 16 3 20 7914947040 = true := by
  decide +kernel

theorem exactSample_16_3 :
    ramseyMaxGap ((16 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((7914947040 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 16 3 (by decide) 7914947040 21184122960 ?_ witnessGap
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
