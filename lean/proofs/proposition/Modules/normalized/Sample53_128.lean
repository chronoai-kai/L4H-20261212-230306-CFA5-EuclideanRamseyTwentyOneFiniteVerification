import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 798145920 (.node 465585120 (.node 387987600 (.node 232792560 (.leaf 103463360) .empty) (.leaf 399072960)) (.node 644656320 (.leaf 581981400) (.leaf 672511840))) (.node 1478917440 (.node 1338557220 (.node 1241560320 (.leaf 1230474960) .empty) (.leaf 1396755360)) (.node 1754897760 (.leaf 1693036800) (.leaf 2007835830))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2677114440 (.node 2370251520 (.node 2289126840 (.node 2184668640 (.leaf 2095133040) .empty) (.leaf 2327925600)) (.node 2483120640 (.leaf 2444321880) (.leaf 2560718160))) (.node 3294910080 (.node 3047466240 (.leaf 2926535040) (.leaf 3259095840)) (.node 3414290880 (.leaf 3325608000) (.leaf 3433690260))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2061876960 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4589339040 (.node 4293729440 (.node 4141257120 (.node 4135491360 (.leaf 3724680960) .empty) (.leaf 4190266080)) (.node 4423058640 (.leaf 4384259880) (.leaf 4578253680))) (.node 4862777920 (.node 4772247480 (.leaf 4655851200) (.leaf 4834922400)) (.node 5206088160 (.leaf 5147302160) (.leaf 5292967680))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6252143040 (.node 5853070080 (.node 5587021440 (.node 5528823300 (.leaf 5431826400) .empty) (.leaf 5669183520)) (.node 5945163840 (.leaf 5883302880) (.leaf 6000874880))) (.node 6560517600 (.node 6479392920 (.leaf 6285399120) (.leaf 6518191680)) (.node 6750984240 (.leaf 6673386720) (.leaf 6867380520))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5420741040 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3569485920 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7948203120 (.node 7515874080 (.node 7449361920 (.node 7242435200 (.leaf 7202875680) .empty) (.leaf 7485176160)) (.node 7623956340 (.leaf 7604556960) (.leaf 7914947040))) (.node 8613324720 (.node 8574525960 (.node 8483995520 (.leaf 8380532160) .empty) (.leaf 8595417600)) (.node 8736567840 (.leaf 8719139520) (.leaf 8768519760))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10043336160 (.node 9611007120 (.node 9337568240 (.node 9053044000 (.leaf 9049810770) .empty) (.leaf 9396354240)) (.node 9719089380 (.leaf 9622092480) (.leaf 9777287520))) (.node 10442409120 (.node 10135429920 (.leaf 10073568960) (.leaf 10191140960)) (.node 10634944320 (.leaf 10475665200) (.leaf 10669659000))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8779605120 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11786654880 (.node 11307067200 (.node 11144943810 (.node 10863652800 (.leaf 10750783680) .empty) (.leaf 11245671360)) (.node 11639628000 (.leaf 11393141760) (.leaf 11675442240))) (.node 12138469200 (.node 11814222420 (.leaf 11794823040) (.leaf 12001749760)) (.node 12764792040 (.leaf 12570798240) (.leaf 12785683680))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13657163520 (.node 13240076850 (.node 12958785840 (.node 12926833920 (.leaf 12909405600) .empty) (.leaf 12969871200)) (.node 13501968480 (.leaf 13243310080) (.leaf 13586620320))) (.node 13967553600 (.node 13834529280 (.leaf 13812358560) (.leaf 13909355460)) (.node 14233602240 (.leaf 14096882800) (.leaf 14263835040))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12803590800 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10708457760 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7116801120 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 15335209890 (.node 14859925080 (.node 14665931280 (.node 14460526080 (.leaf 14381407040) .empty) (.leaf 14782327560)) (.node 14950455520 (.leaf 14898723840) (.leaf 15053918880))) (.node 15994218240 (.node 15519504000 (.node 15497333280 (.leaf 15435937440) .empty) (.leaf 15829894080)) (.node 16192015840 (.leaf 16004488500) (.leaf 16328735280))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 17692234560 (.node 17099671680 (.node 16975949760 (.node 16955058120 (.leaf 16761064320) .empty) (.leaf 16993856880)) (.node 17160137280 (.leaf 17128631520) (.leaf 17430342930))) (.node 18024795360 (.node 17847429600 (.leaf 17776886400) (.leaf 18002624640)) (.node 18099621540 (.leaf 18086191200) (.leaf 18157819680))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 16422456960 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 19687599360 (.node 19050191160 (.node 18650792160 (.node 18571673120 (.leaf 18423868320) .empty) (.leaf 18856197360)) (.node 19140721600 (.leaf 19088989920) (.leaf 19626203520))) (.node 20020160160 (.node 19864965120 (.leaf 19709770080) (.leaf 19935508320)) (.node 20552257440 (.leaf 20184484320) (.leaf 20612723040))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 42833831040 (.node 42523440960 (.node 41989958010 (.node 41957435520 (.leaf 20951330400) .empty) (.leaf 42368245920)) (.node 42767318880 (.leaf 42659236620) (.leaf 42798016800))) (.node 43415812440 (.node 43103380320 (.leaf 43045460640) (.leaf 43199647920)) (.node 43532208720 (.leaf 43491127680) (.leaf 43609806240))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 20736444960 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 18280342080 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 44754369660 (.node 44255090880 (.node 44031049920 (.node 43908258240 (.leaf 43765001280) .empty) (.leaf 44085091050)) (.node 44540976480 (.leaf 44399890080) (.leaf 44696171520))) (.node 45294780960 (.node 44862451920 (.leaf 44851366560) (.leaf 45024819840)) (.node 45448270560 (.leaf 45420415040) (.leaf 45510945480))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 47127560480 (.node 46273987760 (.node 45989463520 (.node 45704939280 (.leaf 45693853920) .empty) (.leaf 46180224090)) (.node 46713707040 (.leaf 46558512000) (.leaf 46849502700))) (.node 47489682240 (.node 47389914000 (.leaf 47235726720) (.leaf 47412084720)) (.node 47681393760 (.leaf 47606078520) (.leaf 47722474800))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 45627341760 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 48944635740 (.node 48369120800 (.node 48221316000 (.node 48098524320 (.leaf 47912941440) .empty) (.leaf 48275357130)) (.node 48731242560 (.leaf 48420852480) (.leaf 48886437600))) (.node 49215085920 (.node 49085974080 (.leaf 49041632640) (.leaf 49208765760)) (.node 49507217760 (.leaf 49485047040) (.leaf 49584815280))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 50464253840 (.node 49895205360 (.node 49701211560 (.node 49638536640 (.leaf 49610681120) .empty) (.leaf 49817607840)) (.node 50071563360 (.leaf 49917376080) (.leaf 50179729600))) (.node 51580180080 (.node 51317826560 (.leaf 50748778080) (.leaf 51425992800)) (.node 51679948320 (.leaf 51602350800) (.leaf 51796344600))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 49597067520 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 47800072320 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 43722675360 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14325696000 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 53076703680 (.node 52411582080 (.node 52282470240 (.node 52012509120 (.leaf 51990338400) .empty) (.leaf 52288790400)) (.node 52766313600 (.leaf 52611118560) (.leaf 52921508640))) (.node 53675313120 (.node 53399031840 (.node 53276240160 (.leaf 53128435360) .empty) (.leaf 53584614720)) (.node 53775081360 (.leaf 53697483840) (.leaf 53891477640))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 55317332070 (.node 54648053460 (.node 54261829440 (.node 54107642160 (.leaf 54085471440) .empty) (.leaf 54369995680)) (.node 54939044160 (.leaf 54783849120) (.leaf 55223568400))) (.node 55803702240 (.node 55616258880 (.leaf 55508092640) (.leaf 55792616880)) (.node 55986610680 (.leaf 55870214400) (.leaf 56049285600))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 54007873920 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 56801384640 (.node 56472736320 (.node 56180604480 (.node 56103006960 (.leaf 56090754720) .empty) (.leaf 56202775200)) (.node 56646189600 (.leaf 56601848160) (.leaf 56743186500))) (.node 57412465110 (.node 57242465280 (.leaf 56956579680) (.leaf 57318701440)) (.node 57589297920 (.leaf 57466506240) (.leaf 57774880800))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 58974115200 (.node 58452095520 (.node 58081743720 (.node 58006428480 (.leaf 57965347440) .empty) (.leaf 58297908240)) (.node 58730237280 (.leaf 58699539360) (.leaf 58838319540))) (.node 59698358720 (.node 59507598150 (.leaf 59129310240) (.leaf 59540120640)) (.node 59982882960 (.leaf 59827687920) (.leaf 59993968320))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 57887749920 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 56077141120 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 61146845760 (.node 60825370320 (.node 60267407200 (.node 60239551680 (.leaf 60176876760) .empty) (.leaf 60393041280)) (.node 60933452580 (.leaf 60836455680) (.leaf 60991650720))) (.node 61922820960 (.node 61656772320 (.node 61602731190 (.leaf 61287932160) .empty) (.leaf 61779564000)) (.node 62078016000 (.leaf 61965146880) (.leaf 62155613520))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 63028585620 (.node 62853991200 (.node 62584441920 (.node 62488174320 (.leaf 62272009800) .empty) (.leaf 62642361600)) (.node 62920503360 (.leaf 62889805440) (.leaf 63009186240))) (.node 63730386720 (.node 63319576320 (.leaf 63164381280) (.leaf 63697864230)) (.node 63785161440 (.leaf 63736152480) (.leaf 63888624800))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 62196694560 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 64800983520 (.node 64250746560 (.node 64173149040 (.node 64134350280 (.leaf 64017954000) .empty) (.leaf 64184234400)) (.node 64429817760 (.leaf 64367142840) (.leaf 64457673280))) (.node 65181916800 (.node 65026721760 (.leaf 65015636400) (.leaf 65123718660)) (.node 65478198240 (.leaf 65264078880) (.leaf 65540059200))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 66797771040 (.node 66268282080 (.node 66113087040 (.node 66074288280 (.leaf 65880294480) .empty) (.leaf 66155412960)) (.node 66462275880 (.leaf 66345879600) (.leaf 66711696480))) (.node 67080071520 (.node 66837330560 (.leaf 66832627680) (.leaf 67044257280)) (.node 67199452320 (.leaf 67110769440) (.leaf 67218851700))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 65847038400 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 63979155240 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 60060480480 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 68441012640 (.node 68190312960 (.node 68078890880 (.node 67975427520 (.leaf 67543098480) .empty) (.leaf 68169421320)) (.node 68363415120 (.leaf 68208220080) (.leaf 68374500480))) (.node 68991249600 (.node 68647939360 (.node 68620083840 (.leaf 68557408920) .empty) (.leaf 68932463600)) (.node 69205902480 (.leaf 69078129120) (.leaf 69216987840))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 70229839680 (.node 69730325280 (.node 69638231520 (.node 69454344960 (.leaf 69372182880) .empty) (.leaf 69668464320)) (.node 70037304480 (.leaf 69786036320) (.leaf 70070560560))) (.node 70458548160 (.node 70303353120 (.leaf 70264554360) (.leaf 70345679040)) (.node 70901962560 (.leaf 70739839170) (.leaf 70988037120))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 69313984740 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 72359687400 (.node 71409117780 (.node 71301035520 (.node 71270337600 (.leaf 71234523360) .empty) (.leaf 71389718400)) (.node 71733364560 (.leaf 71700108480) (.leaf 72165693600))) (.node 72521729280 (.node 72398486160 (.leaf 72380579040) (.leaf 72504300960)) (.node 72564766560 (.leaf 72553681200) (.leaf 72834972210))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 73858730400 (.node 73504250820 (.node 73407253920 (.node 73181515680 (.leaf 73096863840) .empty) (.leaf 73429424640)) (.node 73691778160 (.leaf 73562448960) (.leaf 73828497600))) (.node 74227570560 (.node 73976302400 (.leaf 73920591360) (.leaf 74055421440)) (.node 74454820440 (.leaf 74260826640) (.leaf 74493619200))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 72838205440 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 71027596640 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 75786911200 (.node 75114399360 (.node 75030832800 (.node 74930105250 (.leaf 74648814240) .empty) (.leaf 75092228640)) (.node 75571816320 (.leaf 75424789440) (.leaf 75599383860))) (.node 76472355960 (.node 76017352320 (.leaf 75923630640) (.leaf 76355959680)) (.node 76570845120 (.leaf 76549953480) (.leaf 76588752240))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 77442324960 (.node 77025238290 (.node 76743947280 (.node 76723526880 (.leaf 76711995360) .empty) (.leaf 76755032640)) (.node 77287129920 (.leaf 77028471520) (.leaf 77371781760))) (.node 77694516900 (.node 77619690720 (.leaf 77597520000) (.leaf 77681086560)) (.node 77882044240 (.leaf 77752715040) (.leaf 78018763680))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 76694567040 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 79221098880 (.node 78645086520 (.node 78245687520 (.node 78166568480 (.leaf 78110857440) .empty) (.leaf 78451092720)) (.node 78735616960 (.leaf 78683885280) (.leaf 79120371330))) (.node 79615055520 (.node 79304665440 (.leaf 79282494720) (.leaf 79459860480)) (.node 79789649940 (.leaf 79779379680) (.leaf 80113896720))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 81562047840 (.node 80884833120 (.node 80761111200 (.node 80740219560 (.leaf 80546225760) .empty) (.leaf 80779018320)) (.node 81313071840 (.leaf 80945298720) (.leaf 81477396000))) (.node 81871352640 (.node 81787786080 (.leaf 81632591040) (.leaf 81809956800)) (.node 82356834560 (.leaf 82065503520) (.leaf 82641358800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 53 128 28167899760) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 80207618400 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 78048996480 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 74545350880 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 67509842400 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 51912740880 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 53 128 28167899760) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (128 * (maximumGapScale / 10) : ℕ) 76588752240 =
      [0, 2560718160, 14200346160, 16993856880, 29797447680, 43066623600, 71234523360, 71234523360, 71700108480, 79149470400, 80313433200, 80546225760, 95444949600, 97772875200, 101264763600, 104989444560, 105920614800, 117094657680, 118956998160, 120120960960, 121052131200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 128 76588752240 = 28167899760 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 53 128 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 53 128 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 53 128 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 53 128 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 53 128 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 53 128 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 53 128 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 53 128 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 53 128 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 53 128 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 53 128 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 53 128 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 53 128 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 53 128 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 53 128 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 53 128 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 53 128 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 53 128 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 53 128 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 53 128 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 53 128 20 phases = true := by
  decide +kernel

theorem exactSample_53_128 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((128 : ℕ) : ℝ)/10) =
      ((28167899760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 53 128 (by decide) 28167899760 76588752240 phases ?_ phasesBound witnessGap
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
