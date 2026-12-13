import CertificateBounds

private theorem witnessPoints :
    intSortedPoints (65 * maximumGapScale : ℕ) 21 (6 * (maximumGapScale / 10) : ℕ) 20519001360 =
      [0, 4090497840, 4822131600, 6584703840, 13801273200, 13801273200, 44230586400, 46891072800, 49085974080, 59229078480, 70702426080, 77187361680, 86000222880, 90123976800, 90556305840, 102461982480, 104690139840, 109079942400, 129233126880, 129399407280, 134520843600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 65 6 20519001360 = 30429313200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : scaledColumnCheck 65 6 0 30429313200 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 65 6 1 30429313200 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 65 6 2 30429313200 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 65 6 3 30429313200 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 65 6 4 30429313200 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 65 6 5 30429313200 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 65 6 6 30429313200 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 65 6 7 30429313200 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 65 6 8 30429313200 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 65 6 9 30429313200 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 65 6 10 30429313200 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 65 6 11 30429313200 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 65 6 12 30429313200 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 65 6 13 30429313200 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 65 6 14 30429313200 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 65 6 15 30429313200 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 65 6 16 30429313200 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 65 6 17 30429313200 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 65 6 18 30429313200 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 65 6 19 30429313200 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 65 6 20 30429313200 = true := by
  decide +kernel

theorem exactSample_65_6 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((30429313200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 65 6 (by decide) 30429313200 20519001360 (by decide) ?_ witnessGap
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
