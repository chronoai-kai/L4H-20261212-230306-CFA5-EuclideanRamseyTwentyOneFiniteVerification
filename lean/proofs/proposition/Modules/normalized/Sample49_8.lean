import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1038612960 (.node 637116480 (.node 413853440 (.node 387987600 (.leaf 253955520) .empty) (.leaf 465585120)) (.node 775975200 (.leaf 698377680) (.leaf 931170240))) (.node 1566059040 (.node 1150269120 (.leaf 1138096960) (.leaf 1163962800)) (.node 1889727840 (.leaf 1804142340) (.leaf 2113040160))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2793510720 (.node 2444321880 (.node 2363739840 (.leaf 2327925600) (.leaf 2370251520)) (.node 2638315680 (.leaf 2483120640) (.leaf 2677114440))) (.node 3259095840 (.node 2916033120 (.leaf 2832309480) (.leaf 3174444000)) (.node 3438167040 (.leaf 3388425040) (.leaf 3491888400))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2124232110 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4763293920 (.node 4190266080 (.node 4135491360 (.leaf 4112668560) (.leaf 4138534400)) (.node 4500656160 (.leaf 4423058640) (.leaf 4655851200))) (.node 5208733530 (.node 4874950080 (.leaf 4862777920) (.leaf 4888643760)) (.node 5528823300 (.leaf 5290740000) (.leaf 5638753120))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6640714080 (.node 6169002840 (.node 6088420800 (.leaf 6052606560) (.leaf 6094932480)) (.node 6518191680 (.leaf 6362996640) (.leaf 6556990440))) (.node 7113106000 (.node 6899124960 (.leaf 6673386720) (.leaf 6983776800)) (.node 7162848000 (.leaf 7138971840) (.leaf 7216569360))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5848913070 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3724680960 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8487974880 (.node 8147739600 (.node 7863215360 (.node 7860172320 (.leaf 7837349520) .empty) (.leaf 7914947040)) (.node 8225337120 (.leaf 8211228480) (.leaf 8380532160))) (.node 8919630720 (.node 8599631040 (.leaf 8587458880) (.leaf 8613324720)) (.node 9015420960 (.leaf 8933414490) (.leaf 9253504260))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10281671400 (.node 9819613440 (.node 9777287520 (.leaf 9725555840) (.leaf 9813101760)) (.node 10087677600 (.leaf 9893683800) (.leaf 10242872640))) (.node 10837786960 (.node 10623805920 (.leaf 10398067680) (.leaf 10708457760)) (.node 10863652800 (.leaf 10845394560) (.leaf 10887528960))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9363434080 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11935909440 (.node 11587896320 (.node 11174042880 (.leaf 11138228640) (.leaf 11584853280)) (.node 11697826140 (.leaf 11639628000) (.leaf 11872420560))) (.node 12338005680 (.node 12105213120 (.leaf 11950018080) (.leaf 12212655840)) (.node 12644311680 (.leaf 12570798240) (.leaf 12658095450))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13618364760 (.node 13450236800 (.node 12978185220 (.leaf 12740101920) (.leaf 13088115040)) (.node 13537782720 (.leaf 13501968480) (.leaf 13544294400))) (.node 14083949880 (.node 13967553600 (.leaf 13812358560) (.leaf 14006352360)) (.node 14277943680 (.leaf 14122748640) (.leaf 14394339960))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12725993280 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10941250320 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7449361920 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 15364308960 (.node 14898723840 (.node 14665931280 (.node 14588333760 (.leaf 14570075520) .empty) (.leaf 14862909600)) (.node 15309534240 (.leaf 14923228320) (.leaf 15312577280))) (.node 15674699040 (.node 15597101520 (.leaf 15422507100) (.leaf 15660590400)) (.node 15937336800 (.leaf 15829894080) (.leaf 16062686640))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 17226649440 (.node 16702866180 (.node 16450674240 (.leaf 16382776410) (.leaf 16464782880)) (.node 16812796000 (.leaf 16761064320) (.leaf 17174917760))) (.node 17537039520 (.node 17268975360 (.leaf 17262463680) (.leaf 17343045720)) (.node 17692234560 (.leaf 17555297760) (.leaf 17731033320))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 16295479200 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 18587590560 (.node 18294756480 (.node 18119020920 (.leaf 18002624640) (.leaf 18157819680)) (.node 18507008520 (.leaf 18313014720) (.leaf 18581078880))) (.node 19088989920 (.node 18647909280 (.leaf 18623404800) (.leaf 19037258240)) (.node 19385271360 (.leaf 19147188060) (.leaf 19399380000))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 40214914740 (.node 39807527760 (.node 19662017760 (.leaf 19554575040) (.leaf 19787367600)) (.node 40040320320 (.leaf 39861249120) (.leaf 40124972160))) (.node 40816295520 (.node 40505905440 (.leaf 40467106680) (.leaf 40661100480)) (.node 40929164640 (.leaf 40855094280) (.leaf 40971490560))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 19467277830 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 17847429600 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 42135453360 (.node 41411209840 (.node 41204283120 (.leaf 41186376000) (.leaf 41409688320)) (.node 41495273820 (.leaf 41437075680) (.leaf 41733357120))) (.node 42368245920 (.node 42161319200 (.leaf 42149147040) (.leaf 42260803200)) (.node 42601038480 (.leaf 42523440960) (.leaf 42662299680))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 43765001280 (.node 43299416160 (.node 42911428560 (.leaf 42885562720) (.leaf 43045460640)) (.node 43585930080 (.leaf 43532208720) (.leaf 43661537920))) (.node 44230586400 (.node 43939595700 (.leaf 43849653120) (.leaf 44191787640)) (.node 44394910560 (.leaf 44385781440) (.leaf 44540976480))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 42833831040 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 45135890800 (.node 44911056960 (.node 44696171520 (.leaf 44653845600) (.leaf 44899865010)) (.node 44941216320 (.leaf 44928964080) (.leaf 45134369280))) (.node 45886000160 (.node 45219954780 (.leaf 45161756640) (.leaf 45860134320)) (.node 46092926880 (.leaf 45985484160) (.leaf 46236183840))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 47256889680 (.node 46636109520 (.node 46558512000 (.leaf 46325719440) (.leaf 46610243680)) (.node 46791304560 (.leaf 46770141600) (.leaf 47024097120))) (.node 47574334080 (.node 47386218880 (.leaf 47310611040) (.leaf 47489682240)) (.node 47748340640 (.leaf 47664276660) (.leaf 47955267360))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 46248121920 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 44579775240 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 41175184050 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14433138720 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 48653645040 (.node 48378526560 (.node 48265657440 (.node 48119591520 (.leaf 48110462400) .empty) (.leaf 48304456200)) (.node 48624545970 (.leaf 48420852480) (.leaf 48635737920))) (.node 48886437600 (.node 48859050240 (.leaf 48665897280) (.leaf 48860571760)) (.node 49352022720 (.leaf 48944635740) (.leaf 49584815280))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 50494822560 (.node 49972802880 (.node 49817607840 (.leaf 49690630080) (.leaf 49960864800)) (.node 50283192960 (.leaf 50050400400) (.leaf 50360790480))) (.node 51035292000 (.node 50748778080 (.leaf 50515985520) (.leaf 50944813920)) (.node 51110899840 (.leaf 51104813760) (.leaf 51214363200))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 49610681120 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 52029137160 (.node 51709047390 (.node 51473021600 (.leaf 51388957620) (.leaf 51679948320)) (.node 51844272480 (.leaf 51835143360) (.leaf 51990338400))) (.node 52360418880 (.node 52145533440 (.leaf 52103207520) (.leaf 52300728480)) (.node 52417124760 (.leaf 52378326000) (.leaf 52611118560))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 53775081360 (.node 53415311040 (.node 53309496240 (.leaf 53076703680) (.leaf 53335362080)) (.node 53685545760 (.leaf 53542288800) (.leaf 53697483840))) (.node 54240666480 (.node 54085471440 (.leaf 54007873920) (.leaf 54219503520)) (.node 54669494880 (.leaf 54473459040) (.leaf 54759972960))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 52669316700 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 51299015040 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 55559824320 (.node 55113638580 (.node 55010672640 (.node 54939044160 (.leaf 54835580800) .empty) (.leaf 55023696000)) (.node 55404629280 (.leaf 55197702560) (.leaf 55433728350))) (.node 55870214400 (.node 55715019360 (.leaf 55568953440) (.leaf 55753818120)) (.node 56085099840 (.leaf 56025409440) (.leaf 56103006960))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 57410226720 (.node 56948411520 (.node 56393997660 (.leaf 56335799520) (.leaf 56801384640)) (.node 57139992000 (.leaf 57060043040) (.leaf 57266969760))) (.node 57810152400 (.node 57499762320 (.leaf 57422164800) (.leaf 57732554880)) (.node 57944184480 (.leaf 57814716960) (.leaf 57965347440))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 56141805720 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 59158409310 (.node 58735353600 (.node 58560261760 (.leaf 58554175680) (.leaf 58663725120)) (.node 58838319540 (.leaf 58748376960) (.leaf 59129310240))) (.node 59711291640 (.node 59478499080 (.leaf 59284505280) (.leaf 59594895360)) (.node 59809780800 (.leaf 59750090400) (.leaf 59827687920))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 60991650720 (.node 60526065600 (.node 60060480480 (.leaf 59905285440) (.leaf 60422602240)) (.node 60784724000 (.leaf 60673092480) (.leaf 60864672960))) (.node 61457235840 (.node 61146845760 (.leaf 61134907680) (.leaf 61224443280)) (.node 61539397920 (.leaf 61534833360) (.leaf 61668865440))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 59866486680 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 58198140000 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 54829494720 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 62883090270 (.node 62388406080 (.node 62278856640 (.node 62242910730 (.leaf 61922820960) .empty) (.leaf 62284942720)) (.node 62473057920 (.leaf 62460034560) (.leaf 62563000500))) (.node 63319576320 (.node 63009186240 (.leaf 62952009120) (.leaf 63203180040)) (.node 63534461760 (.leaf 63474771360) (.leaf 63552368880))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 64716331680 (.node 64250746560 (.node 63785161440 (.leaf 63629966400) (.leaf 64147283200)) (.node 64524620160 (.leaf 64509404960) (.leaf 64589353920))) (.node 65181916800 (.node 64871526720 (.leaf 64859588640) (.leaf 64949124240)) (.node 65264078880 (.leaf 65259514320) (.leaf 65393546400))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 63591167640 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 66733867200 (.node 66113087040 (.node 65967591690 (.leaf 65647501920) (.leaf 66009623680)) (.node 66287681460 (.leaf 66184715520) (.leaf 66676690080))) (.node 67199452320 (.node 66927861000 (.leaf 66759733040) (.leaf 67044257280)) (.node 67354647360 (.leaf 67315848600) (.leaf 67509842400))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 68732003340 (.node 68314034880 (.node 68234085920 (.leaf 67975427520) (.leaf 68249301120)) (.node 68584269600 (.leaf 68441012640) (.leaf 68673805200))) (.node 68988759840 (.node 68955606720 (.leaf 68906597760) (.leaf 68984195280)) (.node 69118227360 (.leaf 69010061120) (.leaf 69139390320))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 67871964160 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 65414709360 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 70430330880 (.node 69760170480 (.node 69692272650 (.leaf 69604975440) (.leaf 69734304640)) (.node 69909396480 (.leaf 69837768000) (.leaf 70012362420))) (.node 70768938240 (.node 70484414000 (.leaf 70458548160) (.leaf 70652541960)) (.node 71040529560 (.leaf 70924133280) (.leaf 71079328320))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 72398486160 (.node 71958766880 (.node 71428517160 (.leaf 71234523360) (.leaf 71700108480)) (.node 72038715840 (.leaf 71973982080) (.leaf 72308950560))) (.node 72680287680 (.node 72559650240 (.leaf 72456684300) (.leaf 72631278720)) (.node 72734742080 (.leaf 72708876240) (.leaf 72842908320))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 71118127080 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 73737043380 (.node 73458985600 (.node 73329656400 (.leaf 73096863840) (.leaf 73416953610)) (.node 73562448960 (.leaf 73484851440) (.leaf 73634077440))) (.node 74377222920 (.node 74155011840 (.leaf 73795241520) (.leaf 74209094960)) (.node 74765210520 (.leaf 74493619200) (.leaf 74804009280))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 76181365260 (.node 75541185720 (.node 75153198120 (.leaf 75114399360) (.leaf 75424789440)) (.node 75763396800 (.leaf 75698663040) (.leaf 76123167120))) (.node 76459423040 (.node 76355959680 (.leaf 76284331200) (.leaf 76433557200)) (.node 76588752240 (.leaf 76501455030) (.leaf 76821544800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 49 8 24676011360) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 74959204320 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 72864071280 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 69372182880 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 61690028400 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 47984366430 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 49 8 24676011360) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (49 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 19787367600 =
      [0, 0, 5121436320, 5121436320, 13269175920, 13269175920, 37945187280, 37945187280, 42368245920, 42368245920, 64716331680, 64716331680, 67044257280, 67044257280, 72165693600, 82641358800, 82641358800, 92418646320, 92418646320, 112438806480, 112438806480] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 49 8 19787367600 = 24676011360 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 49 8 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 49 8 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 49 8 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 49 8 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 49 8 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 49 8 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 49 8 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 49 8 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 49 8 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 49 8 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 49 8 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 49 8 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 49 8 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 49 8 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 49 8 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 49 8 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 49 8 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 49 8 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 49 8 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 49 8 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 49 8 20 phases = true := by
  decide +kernel

theorem exactSample_49_8 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((24676011360 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 49 8 (by decide) 24676011360 19787367600 phases ?_ phasesBound witnessGap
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
