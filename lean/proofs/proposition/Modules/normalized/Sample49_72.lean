import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1241560320 (.node 646646000 (.node 573027840 (.node 465585120 (.leaf 51731680) .empty) (.leaf 592562880)) (.node 931170240 (.leaf 698377680) (.leaf 1222160940))) (.node 1474352880 (.node 1312103520 (.leaf 1280359080) (.leaf 1468383840)) (.node 1862340480 (.leaf 1629547920) (.leaf 1978736760))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2896974080 (.node 2327925600 (.node 2229907680 (.leaf 2148854400) (.leaf 2285599680)) (.node 2735312580 (.leaf 2483120640) (.leaf 2793510720))) (.node 3491888400 (.node 3005140320 (.leaf 2987504520) (.leaf 3044210400)) (.node 3615131520 (.leaf 3587744160) (.leaf 3642518880))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2069267200 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4888643760 (.node 4190266080 (.node 4035071040 (.leaf 3724680960) (.leaf 4102968870)) (.node 4655851200 (.leaf 4620036960) (.leaf 4859544690))) (.node 5431826400 (.node 5147302160 (.leaf 5121436320) (.leaf 5417717760)) (.node 5587021440 (.leaf 5470625160) (.leaf 5734048320))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6518191680 (.node 6195863520 (.node 6052606560 (.leaf 5975009040) (.leaf 6137258400)) (.node 6285399120 (.leaf 6227200980) (.leaf 6479392920))) (.node 14094531360 (.node 6828581760 (.leaf 6569923360) (.leaf 6983776800)) (.node 14200346160 (.leaf 14113048950) (.leaf 14237102880))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5742216480 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3669906240 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 15597101520 (.node 15131516400 (.node 14970352320 (.node 14898723840 (.leaf 14743528800) .empty) (.leaf 14976321360)) (.node 15480705240 (.leaf 15157382240) (.leaf 15571235680))) (.node 16062686640 (.node 15829894080 (.leaf 15787568160) (.leaf 15985089120)) (.node 16237281060 (.leaf 16140284160) (.leaf 16295479200))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 17089712640 (.node 16993856880 (.node 16507108800 (.leaf 16489473000) (.leaf 16546178880)) (.node 17034937920 (.leaf 17007550560) (.leaf 17062325280))) (.node 17692234560 (.node 17498240760 (.leaf 17226649440) (.leaf 17537039520)) (.node 17750432700 (.leaf 17741243520) (.leaf 17821563760))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 16398942560 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 18507008520 (.node 18200145600 (.node 18122005440 (.leaf 18002624640) (.leaf 18157819680)) (.node 18390612240 (.leaf 18361513170) (.leaf 18416478080))) (.node 19118088990 (.node 19017361440 (.leaf 18919686240) (.leaf 19088989920)) (.node 19476977520 (.leaf 19244184960) (.leaf 19554575040))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 20593188000 (.node 20020160160 (.node 19729169460 (.leaf 19697832000) (.leaf 19787367600)) (.node 20240700480 (.leaf 20071891840) (.leaf 20485745280))) (.node 20951330400 (.node 20640940320 (.leaf 20612723040) (.leaf 20899598720)) (.node 21184122960 (.leaf 20990129160) (.leaf 21242321100))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 19658038400 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 17925027120 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 14433138720 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 22169014560 (.node 21882500640 (.node 21494513040 (.node 21416915520 (.leaf 21332263680) .empty) (.leaf 21727305600)) (.node 22037695680 (.leaf 21998896920) (.leaf 22051804320))) (.node 22813670880 (.node 22503280800 (.leaf 22348085760) (.leaf 22755472740)) (.node 23025300480 (.leaf 22917134240) (.leaf 23279256000))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 24123129030 (.node 23772228480 (.node 23717453760 (.leaf 23512048560) (.leaf 23744841120)) (.node 23977633680 (.leaf 23799615840) (.leaf 24094029960))) (.node 24572548000 (.node 24210426240 (.leaf 24158694560) (.leaf 24464381760)) (.node 24734209500 (.leaf 24676011360) (.leaf 24986401440))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 23366553210 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 26157418560 (.node 25607181600 (.node 25400254880 (.leaf 25320667680) (.leaf 25490785320)) (.node 25995169200 (.leaf 25762376640) (.leaf 26072766720))) (.node 26305559280 (.node 26244298080 (.leaf 26227961760) (.leaf 26247361140)) (.node 26538351840 (.leaf 26499553080) (.leaf 26590083520))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 27831643840 (.node 27417790400 (.node 26896494240 (.leaf 26876959200) (.leaf 27003936960)) (.node 27702314640 (.leaf 27469522080) (.leaf 27791850240))) (.node 28400692320 (.node 28245497280 (.leaf 27935107200) (.leaf 28371593250)) (.node 28569996000 (.leaf 28472320800) (.leaf 28633484880))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 26848741920 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 25141596480 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 29642252640 (.node 29331862560 (.node 29099070000 (.leaf 29073204160) (.leaf 29289536640)) (.node 29487057600 (.leaf 29367676800) (.leaf 29564655120))) (.node 29952642720 (.node 29748438720 (.leaf 29739249540) (.leaf 29797447680)) (.node 30048147360 (.leaf 29991441480) (.leaf 30263032800))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 31000209240 (.node 30509519040 (.node 30482131680 (.leaf 30454744320) (.leaf 30495825360)) (.node 30943503360 (.leaf 30728617920) (.leaf 30982573440))) (.node 31349398080 (.node 31194203040 (.leaf 31090739680) (.leaf 31252401180)) (.node 31504593120 (.leaf 31426995600) (.leaf 31659788160))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 30427356960 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 32513360880 (.node 32247895680 (.node 31918446560 (.leaf 31892580720) (.leaf 32008977000)) (.node 32358165840 (.leaf 32332300000) (.leaf 32421654720))) (.node 32746153440 (.node 32590958400 (.leaf 32519329920) (.leaf 32620057470)) (.node 33289336080 (.leaf 33056543520) (.leaf 33376633290))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 34453298880 (.node 34095156480 (.node 33573860320 (.leaf 33522128640) (.leaf 33987713760)) (.node 34168774640 (.leaf 34114691520) (.leaf 34220506320))) (.node 34834232160 (.node 34744289580 (.leaf 34492097640) (.leaf 34763688960)) (.node 35384469120 (.leaf 34996481520) (.leaf 35500865400))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 33395150880 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 31702114080 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 28982673720 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 21273658560 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 36527268960 (.node 36257441220 (.node 35850054240 (.node 35752036320 (.leaf 35670983040) .empty) (.leaf 36005249280)) (.node 36419102720 (.leaf 36315639360) (.leaf 36509633160))) (.node 37014017040 (.node 36781224480 (.leaf 36566339040) (.leaf 36832956160)) (.node 37164647520 (.leaf 37137260160) (.leaf 37192034880))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 38251493280 (.node 37712394720 (.node 37557199680 (.leaf 37246809600) (.leaf 37625097510)) (.node 38142165600 (.leaf 38074516480) (.leaf 38177979840))) (.node 38643564960 (.node 38410772400 (.leaf 38381673330) (.leaf 38488369920)) (.node 38822636160 (.leaf 38669430800) (.leaf 38939846400))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 37219422240 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 39749329620 (.node 39497137680 (.node 39109150080 (.leaf 38992753800) (.leaf 39264345120)) (.node 39659387040 (.leaf 39574735200) (.leaf 39717992160))) (.node 40092052000 (.node 40001521560 (.leaf 39807527760) (.leaf 40040320320)) (.node 40505905440 (.leaf 40350710400) (.leaf 40919758880))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 41747465760 (.node 41293818720 (.node 41204283120 (.leaf 41010289320) (.leaf 41262481260)) (.node 41437075680 (.leaf 41352423840) (.leaf 41514673200))) (.node 42057855840 (.node 41902660800 (.leaf 41755633920) (.leaf 42019057080)) (.node 42368245920 (.leaf 42071964480) (.leaf 42601038480))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 40971490560 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 38953955040 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 43874550720 (.node 43299416160 (.node 42869645280 (.node 42833831040 (.leaf 42791505120) .empty) (.leaf 43170086960)) (.node 43765001280 (.leaf 43454611200) (.leaf 43847163360))) (.node 44255090880 (.node 43929325440 (.leaf 43901938080) (.leaf 43997793840)) (.node 44484541920 (.leaf 44445471840) (.leaf 44502177720))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 45340827840 (.node 44928964080 (.node 44754369660 (.leaf 44696171520) (.leaf 44851366560)) (.node 45161756640 (.leaf 45006561600) (.leaf 45204082560))) (.node 45860134320 (.node 45510945480 (.leaf 45420415040) (.leaf 45627341760)) (.node 46021298400 (.leaf 46015329360) (.leaf 46248121920))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 44592708160 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 47024097120 (.node 46878601770 (.node 46791304560 (.leaf 46558512000) (.leaf 46843036240)) (.node 46907700840 (.leaf 46897119360) (.leaf 46916654400))) (.node 47635177590 (.node 47597124960 (.leaf 47489682240) (.leaf 47616660000)) (.node 47759231520 (.leaf 47722474800) (.leaf 47955267360))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 49309696800 (.node 48653645040 (.node 48492480960 (.leaf 48265657440) (.leaf 48498450000)) (.node 49093364320 (.leaf 49002833880) (.leaf 49119230160))) (.node 49662412800 (.node 49507217760 (.leaf 49352022720) (.leaf 49584815280)) (.node 49817607840 (.leaf 49759409700) (.leaf 49921071200))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 48246258060 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 46267521300 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 42630137550 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 50748778080 (.node 50557066560 (.node 50258688480 (.node 50068307520 (.leaf 50029237440) .empty) (.leaf 50515985520)) (.node 50611841280 (.leaf 50584453920) (.leaf 50639228640))) (.node 51343692400 (.node 51214363200 (.leaf 51059168160) (.leaf 51272561340)) (.node 51644134080 (.leaf 51524753280) (.leaf 51679948320))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 52611118560 (.node 52145533440 (.node 51912740880 (.leaf 51883641810) (.leaf 51938606720)) (.node 52455923520 (.leaf 52441814880) (.leaf 52494722280))) (.node 53076703680 (.node 52766313600 (.leaf 52640217630) (.leaf 52999106160)) (.node 53180167040 (.leaf 53161355520) (.leaf 53219960640))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 51722274240 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 54134851680 (.node 53594020480 (.node 53503490040 (.leaf 53309496240) (.leaf 53542288800)) (.node 54007873920 (.leaf 53762829120) (.leaf 54115316640))) (.node 54512257800 (.node 54421727360 (.leaf 54163068960) (.leaf 54473459040)) (.node 54764449740 (.leaf 54706251600) (.leaf 54795787200))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 55691143200 (.node 55404629280 (.node 55016641680 (.leaf 54939044160) (.leaf 55249434240)) (.node 55559824320 (.leaf 55521025560) (.leaf 55573932960))) (.node 56103006960 (.node 55870214400 (.leaf 55844348560) (.leaf 56025409440)) (.node 56335799520 (.leaf 56262286080) (.leaf 56371613760))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 54854392320 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 53251298100 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 57680823200 (.node 57294357120 (.node 56888681850 (.leaf 56801384640) (.leaf 57266969760)) (.node 57349131840 (.leaf 57321744480) (.leaf 57499762320))) (.node 58198140000 (.node 57986510400 (.leaf 57732554880) (.leaf 58094676640)) (.node 58314536280 (.leaf 58256338140) (.leaf 58508530080))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 59766426720 (.node 59129310240 (.node 58922383520 (.leaf 58842796320) (.leaf 59012913960)) (.node 59679547200 (.leaf 59517297840) (.leaf 59750090400))) (.node 60370870560 (.node 60021681720 (.leaf 59769489780) (.leaf 60060480480)) (.node 60418622880 (.leaf 60399087840) (.leaf 60526065600))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 58663725120 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 61994449440 (.node 61457235840 (.node 61137146070 (.leaf 60991650720) (.leaf 61224443280)) (.node 61893721890 (.leaf 61767625920) (.leaf 61922820960))) (.node 62265883680 (.node 62155613520 (.leaf 62092124640) (.leaf 62181479360)) (.node 62595332800 (.leaf 62504802360) (.leaf 62621198640))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 63423039680 (.node 63086783760 (.node 62889805440 (.leaf 62853991200) (.leaf 63009186240)) (.node 63261378180 (.leaf 63164381280) (.leaf 63319576320))) (.node 63785161440 (.node 63531205920 (.leaf 63513570120) (.leaf 63570276000)) (.node 64004260320 (.leaf 63976872960) (.leaf 64017954000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 49 72 27935107200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 62811665280 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 60939919040 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 56439262880 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 50011601640 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 35591395840 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 49 72 27935107200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (49 * maximumGapScale : ℕ) 21
      (72 * (maximumGapScale / 10) : ℕ) 38643564960 =
      [0, 5587021440, 33522128640, 33522128640, 48886437600, 51214363200, 52145533440, 56335799520, 58663725120, 59129310240, 72165693600, 75424789440, 77287129920, 83805321600, 87064417440, 88461172800, 88461172800, 97772875200, 101031971040, 104756652000, 109878088320] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 49 72 38643564960 = 27935107200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 49 72 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 49 72 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 49 72 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 49 72 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 49 72 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 49 72 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 49 72 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 49 72 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 49 72 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 49 72 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 49 72 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 49 72 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 49 72 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 49 72 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 49 72 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 49 72 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 49 72 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 49 72 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 49 72 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 49 72 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 49 72 20 phases = true := by
  decide +kernel

theorem exactSample_49_72 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((72 : ℕ) : ℝ)/10) =
      ((27935107200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 49 72 (by decide) 27935107200 38643564960 phases ?_ phasesBound witnessGap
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
