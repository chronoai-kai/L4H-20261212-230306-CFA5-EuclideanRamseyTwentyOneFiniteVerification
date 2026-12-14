import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 698377680 (.node 465585120 (.node 266048640 (.node 232792560 (.leaf 155195040) .empty) (.leaf 362121760)) (.node 598609440 (.leaf 539098560) (.leaf 608842080))) (.node 1008767760 (.node 756575820 (.node 724243520 (.leaf 716284800) .empty) (.leaf 888844320)) (.node 1040719680 (.leaf 1013332320) (.leaf 1086365280))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2172730560 (.node 1655413760 (.node 1523733120 (.node 1513151640 (.leaf 1396755360) .empty) (.leaf 1529779680)) (.node 2017535520 (.leaf 1829084400) (.leaf 2128389120))) (.node 2471182560 (.node 2327925600 (.leaf 2224462240) (.leaf 2401439040)) (.node 2578625280 (.leaf 2560718160) (.leaf 2586584000))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1134863730 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3386073600 (.node 2997204210 (.node 2903060160 (.node 2871108240 (.leaf 2751184800) .empty) (.leaf 2948705760)) (.node 3259095840 (.leaf 3059559360) (.leaf 3375492120))) (.node 3879876000 (.node 3517754240 (.leaf 3392120160) (.leaf 3691424880)) (.node 4035071040 (.leaf 3990729600) (.leaf 4190266080))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4921899840 (.node 4613525280 (.node 4448924480 (.node 4423058640 (.leaf 4333523040) .empty) (.leaf 4481256780)) (.node 4765400640 (.leaf 4733448720) (.leaf 4811046240))) (.node 5254460640 (.node 5237832600 (.leaf 5121436320) (.leaf 5248414080)) (.node 5553765360 (.leaf 5380094720) (.leaf 5562516960))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4226080320 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2618916300 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6285399120 (.node 6026740720 (.node 5897411520 (.node 5853070080 (.leaf 5742216480) .empty) (.leaf 5994408420)) (.node 6088420800 (.leaf 6052606560) (.leaf 6195863520))) (.node 6673386720 (.node 6627741120 (.node 6595789200 (.leaf 6475865760) .empty) (.leaf 6655128480)) (.node 6983776800 (.leaf 6784240320) (.leaf 7100173080))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7715410560 (.node 7449361920 (.node 7416105840 (.node 7242435200 (.leaf 7116801120) .empty) (.leaf 7424857440)) (.node 7604556960 (.leaf 7478460990) (.leaf 7703317440))) (.node 7914947040 (.node 7856748900 (.leaf 7759752000) (.leaf 7889081200)) (.node 8058204000 (.leaf 7950761280) (.leaf 8147739600))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7110754560 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 9340801470 (.node 8846117280 (.node 8535727200 (.node 8517468960 (.leaf 8458129680) .empty) (.leaf 8646580800)) (.node 9104775680 (.leaf 8962513560) (.leaf 9311702400))) (.node 9622092480 (.node 9565657920 (.leaf 9466897440) (.leaf 9577751040)) (.node 9751421680 (.leaf 9719089380) (.leaf 9777287520))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 10398067680 (.node 10200546720 (.node 10010080080 (.node 9920544480 (.leaf 9877055760) .empty) (.leaf 10176360480)) (.node 10320470160 (.leaf 10242872640) (.leaf 10379809440))) (.node 10824854040 (.node 10585935360 (.leaf 10508921280) (.leaf 10708457760)) (.node 11174042880 (.leaf 10967116160) (.leaf 11203141950))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 9813101760 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8338206240 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5587021440 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 12038700960 (.node 11581429860 (.node 11484432960 (.node 11440091520 (.leaf 11427998400) .empty) (.leaf 11567999520)) (.node 11739396240 (.leaf 11675442240) (.leaf 11872420560))) (.node 12269537280 (.node 12242149920 (.node 12105213120 (.leaf 12062887200) .empty) (.leaf 12260408160)) (.node 12371261760 (.leaf 12338005680) (.leaf 12448275840))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 13443770340 (.node 13191578400 (.node 13036383360 (.node 12829456640 (.leaf 12687194520) .empty) (.leaf 13065482430)) (.node 13302432000 (.leaf 13290338880) (.leaf 13430340000))) (.node 13695962280 (.node 13553700160 (.leaf 13537782720) (.leaf 13601736720)) (.node 13901041440 (.leaf 13734761040) (.leaf 13925227680))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 12570798240 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 14927822910 (.node 14433138720 (.node 14200346160 (.node 14131877760 (.leaf 14122748640) .empty) (.leaf 14233602240)) (.node 14782327560 (.leaf 14549535000) (.leaf 14898723840))) (.node 15292680480 (.node 15152679360 (.leaf 15053918880) (.leaf 15164772480)) (.node 15400123200 (.leaf 15306110820) (.leaf 15416040640))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 16062686640 (.node 15787568160 (.node 15609353760 (.node 15597101520 (.leaf 15558302760) .empty) (.leaf 15763381920)) (.node 15985089120 (.leaf 15829894080) (.leaf 15994218240))) (.node 16694552160 (.node 16411875480 (.leaf 16380131040) (.leaf 16631735120)) (.node 16916259360 (.leaf 16761064320) (.leaf 17015019840))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 15464077200 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 13967553600 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 17625722400 (.node 17326417680 (.node 17262463680 (.node 17168451300 (.leaf 17155020960) .empty) (.leaf 17278381120)) (.node 17459442000 (.leaf 17420643240) (.leaf 17471694240))) (.node 17883946080 (.node 17847429600 (.leaf 17692234560) (.leaf 17856558720)) (.node 18242471520 (.leaf 17925027120) (.leaf 18274215960))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 19140721600 (.node 18889453440 (.node 18778599840 (.node 18623404800 (.leaf 18556892640) .empty) (.leaf 18877360320)) (.node 19017361440 (.leaf 18909918720) (.leaf 19030791780))) (.node 19409079690 (.node 19282983720 (.leaf 19188758160) (.leaf 19321782480)) (.node 19554575040 (.leaf 19488062880) (.leaf 19709770080))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 18494075600 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 20739700800 (.node 20419233120 (.node 20136556440 (.node 20104812000 (.leaf 19787367600) .empty) (.leaf 20356416080)) (.node 20632772160 (.leaf 20485745280) (.leaf 20640940320))) (.node 20893132260 (.node 20772259200 (.leaf 20751793920) (.leaf 20879701920)) (.node 21051098640 (.leaf 21003062080) (.leaf 21145324200))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 22281573600 (.node 21608627040 (.node 21416915520 (.node 21350403360 (.leaf 21271420170) .empty) (.leaf 21572110560)) (.node 21934232320 (.leaf 21649708080) (.leaf 21967152480))) (.node 22602041280 (.node 22495112640 (.leaf 22348085760) (.leaf 22503280800)) (.node 22742042400 (.leaf 22634599680) (.leaf 22755472740))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 21261720480 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 19746286560 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 17027112960 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 11329237920 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 23512048560 (.node 23279256000 (.node 23133760650 (.node 23124060960 (.leaf 23007664680) .empty) (.leaf 23212743840)) (.node 23470967520 (.leaf 23434451040) (.leaf 23498354880))) (.node 24158694560 (.node 23829492960 (.node 23811353280 (.leaf 23796572800) .empty) (.leaf 24143914080)) (.node 24326822520 (.leaf 24210426240) (.leaf 24365621280))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 25056944640 (.node 24727743040 (.node 24617813220 (.node 24604382880 (.leaf 24496940160) .empty) (.leaf 24676011360)) (.node 24986401440 (.leaf 24870005160) (.leaf 24996101130))) (.node 25360695360 (.node 25141596480 (.leaf 25075084320) (.leaf 25296791520)) (.node 25656190560 (.leaf 25374389040) (.leaf 25658913280))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 24464381760 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 26538351840 (.node 26227961760 (.node 26021035040 (.node 26006254560 (.leaf 25691833440) .empty) (.leaf 26072766720)) (.node 26359280640 (.leaf 26251837920) (.leaf 26480153700))) (.node 26858441610 (.node 26732345640 (.leaf 26590083520) (.leaf 26848741920)) (.node 26937424800 (.leaf 26919285120) (.leaf 27003936960))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 27935107200 (.node 27554173920 (.node 27518531040 (.node 27236729520 (.leaf 27223035840) .empty) (.leaf 27536034240)) (.node 27868595040 (.leaf 27624717120) (.leaf 27883375520))) (.node 28400692320 (.node 28221621120 (.leaf 28114178400) (.leaf 28342494180)) (.node 28594686120 (.leaf 28452424000) (.leaf 28711082400))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 27159132000 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 25673693760 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 58536747360 (.node 29099070000 (.node 29021472480 (.node 28866277440 (.leaf 28799765280) .empty) (.leaf 29085376320)) (.node 58405066720 (.leaf 58231396080) (.leaf 58530700800))) (.node 59047148160 (.node 58925616750 (.node 58663725120 (.leaf 58547328840) .empty) (.leaf 58974115200)) (.node 59129310240 (.leaf 59051712720) (.leaf 59171636160))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 59827687920 (.node 59594895360 (.node 59451638400 (.node 59439700320 (.leaf 59344195680) .empty) (.leaf 59461871040)) (.node 59764199040 (.leaf 59698358720) (.leaf 59794431840))) (.node 60393041280 (.node 60093736560 (.leaf 60060480480) (.leaf 60267407200)) (.node 60409669320 (.leaf 60399087840) (.leaf 60526065600))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 59303904660 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 61313978880 (.node 60991650720 (.node 60909488640 (.node 60836455680 (.leaf 60820119360) .empty) (.leaf 60914053200)) (.node 61206536160 (.leaf 61166245140) (.leaf 61302040800))) (.node 61560699200 (.node 61418437080 (.leaf 61324211520) (.leaf 61457235840)) (.node 61656772320 (.leaf 61626539520) (.leaf 61690028400))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 62682459840 (.node 62272009800 (.node 62255381760 (.node 62129747680 (.leaf 61956077040) .empty) (.leaf 62261428320)) (.node 62504802360 (.leaf 62388406080) (.leaf 62650297710))) (.node 62853991200 (.node 62776393680 (.leaf 62771829120) (.leaf 62799216480)) (.node 63028585620 (.leaf 62961433920) (.leaf 63068876640))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 61922820960 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 60787957230 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 28781625600 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 64117722240 (.node 63488880000 (.node 63319576320 (.node 63280777560 (.leaf 63186552000) .empty) (.leaf 63423039680)) (.node 63785161440 (.leaf 63552368880) (.leaf 63992088160))) (.node 64417026960 (.node 64250746560 (.node 64134350280 (.leaf 64123768800) .empty) (.leaf 64354209920)) (.node 64661556960 (.leaf 64638734160) (.leaf 64716331680))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 65414709360 (.node 65143118040 (.node 65026721760 (.node 64931217120 (.leaf 64890926100) .empty) (.leaf 65048892480)) (.node 65285380160 (.leaf 65181916800) (.leaf 65351220480))) (.node 65854428640 (.node 65802696960 (.leaf 65647501920) (.leaf 65843537760)) (.node 65986109280 (.leaf 65980062720) (.leaf 65996690760))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 64823774400 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 66889062240 (.node 66578672160 (.node 66501074640 (.node 66279367440 (.leaf 66216550400) .empty) (.leaf 66523897440)) (.node 66753266580 (.leaf 66686114880) (.leaf 66793557600))) (.node 67131554490 (.node 67005458520 (.leaf 66911232960) (.leaf 67044257280)) (.node 67213560960 (.leaf 67147720640) (.leaf 67277049840))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 68363415120 (.node 67859031240 (.node 67842403200 (.node 67705878240 (.leaf 67665037440) .empty) (.leaf 67848449760)) (.node 68078890880 (.leaf 67975427520) (.leaf 68141707920))) (.node 68548455360 (.node 68413625280 (.leaf 68386237920) (.leaf 68441012640)) (.node 68655898080 (.leaf 68615607060) (.leaf 68751402720))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 67509842400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 66113087040 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 69704743680 (.node 69139390320 (.node 69010061120 (.node 68993894970 (.leaf 68867799000) .empty) (.leaf 69075901440)) (.node 69527377920 (.leaf 69372182880) (.leaf 69656707120))) (.node 70275965760 (.node 70004048400 (.leaf 69837768000) (.leaf 70225755600)) (.node 70410795840 (.leaf 70303353120) (.leaf 70477947540))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 71567084160 (.node 71001730800 (.node 70872401600 (.node 70866956160 (.leaf 70856235450) .empty) (.leaf 70938241920)) (.node 71389718400 (.leaf 71234523360) (.leaf 71519047600))) (.node 72088096080 (.node 71866388880 (.leaf 71700108480) (.leaf 72049297320)) (.node 72165693600 (.leaf 72138306240) (.leaf 72273136320))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 70730139480 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 73381388080 (.node 72800582400 (.node 72729296640 (.node 72718575930 (.leaf 72592479960) .empty) (.leaf 72734742080)) (.node 73096863840 (.leaf 72864071280) (.leaf 73252058880))) (.node 74000646720 (.node 73728729360 (.leaf 73429424640) (.leaf 73950436560)) (.node 74135476800 (.leaf 74028034080) (.leaf 74202628500))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 75890374560 (.node 74959204320 (.node 74662922880 (.node 74597082560 (.leaf 74580916410) .empty) (.leaf 74726411760)) (.node 75291765120 (.leaf 75114399360) (.leaf 75591069840))) (.node 76459423040 (.node 76064968980 (.leaf 75997817280) (.leaf 76317160920)) (.node 76588752240 (.leaf 76525263360) (.leaf 76821544800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 41 4 22183761600) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 74454820440 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 72340288020 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 68773573440 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 63164381280 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 22865402560 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 41 4 22183761600) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (41 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 23498354880 =
      [0, 10626295680, 10681070400, 14378364000, 16377641280, 16569352800, 16569352800, 38753114400, 38890051200, 44723558880, 50118868800, 53679225600, 53761387680, 61155974880, 61183362240, 71015424480, 76219022880, 76383347040, 81997755840, 94869815040, 94979364480] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 41 4 23498354880 = 22183761600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 41 4 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 41 4 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 41 4 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 41 4 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 41 4 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 41 4 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 41 4 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 41 4 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 41 4 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 41 4 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 41 4 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 41 4 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 41 4 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 41 4 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 41 4 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 41 4 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 41 4 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 41 4 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 41 4 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 41 4 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 41 4 20 phases = true := by
  decide +kernel

theorem exactSample_41_4 :
    ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((22183761600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 41 4 (by decide) 22183761600 23498354880 phases ?_ phasesBound witnessGap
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
