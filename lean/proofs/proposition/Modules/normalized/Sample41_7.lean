import CertificateBounds

private theorem cover_0 : scaledColumnCheck 41 7 0 18778599840 = true := by
  decide +kernel

private theorem cover_1 : scaledColumnCheck 41 7 1 18778599840 = true := by
  decide +kernel

private theorem cover_2 : scaledColumnCheck 41 7 2 18778599840 = true := by
  decide +kernel

private theorem cover_3 : scaledColumnCheck 41 7 3 18778599840 = true := by
  decide +kernel

private theorem cover_4 : scaledColumnCheck 41 7 4 18778599840 = true := by
  decide +kernel

private theorem cover_5 : scaledColumnCheck 41 7 5 18778599840 = true := by
  decide +kernel

private theorem cover_6 : scaledColumnCheck 41 7 6 18778599840 = true := by
  decide +kernel

private theorem cover_7 : scaledColumnCheck 41 7 7 18778599840 = true := by
  decide +kernel

private theorem cover_8 : scaledColumnCheck 41 7 8 18778599840 = true := by
  decide +kernel

private theorem cover_9 : scaledColumnCheck 41 7 9 18778599840 = true := by
  decide +kernel

private theorem cover_10 : scaledColumnCheck 41 7 10 18778599840 = true := by
  decide +kernel

private theorem cover_11 : scaledColumnCheck 41 7 11 18778599840 = true := by
  decide +kernel

private theorem cover_12 : scaledColumnCheck 41 7 12 18778599840 = true := by
  decide +kernel

private theorem cover_13 : scaledColumnCheck 41 7 13 18778599840 = true := by
  decide +kernel

private theorem cover_14 : scaledColumnCheck 41 7 14 18778599840 = true := by
  decide +kernel

private theorem cover_15 : scaledColumnCheck 41 7 15 18778599840 = true := by
  decide +kernel

private theorem cover_16 : scaledColumnCheck 41 7 16 18778599840 = true := by
  decide +kernel

private theorem cover_17 : scaledColumnCheck 41 7 17 18778599840 = true := by
  decide +kernel

private theorem cover_18 : scaledColumnCheck 41 7 18 18778599840 = true := by
  decide +kernel

private theorem cover_19 : scaledColumnCheck 41 7 19 18778599840 = true := by
  decide +kernel

private theorem cover_20 : scaledColumnCheck 41 7 20 18778599840 = true := by
  decide +kernel

theorem exactSample_41_7 :
    ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((18778599840 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_columns 41 7 (by decide) 18778599840 44075391360 (by decide) ?_ (by decide +kernel)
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
