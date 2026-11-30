#!/usr/bin/env python3
"""Exercise the actual report-builder CLI in normal, -O and -OO Python."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess


def require(ok,message):
    if not ok:
        raise ValueError(message)


def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repository',type=Path,required=True)
    p.add_argument('--evidence-root',type=Path,required=True)
    p.add_argument('--reference-report',type=Path,required=True)
    p.add_argument('--refresh',type=Path,help='The same reviewed refresh used by the reference report')
    p.add_argument('--work',type=Path,required=True)
    args=p.parse_args()
    require(not args.work.exists(),'Fresh renderer-test workspace required')
    args.work.mkdir(parents=True)
    builder=Path(__file__).with_name('build_report.py').resolve()
    reference=json.loads(args.reference_report.with_suffix('.build.json').read_text())
    if reference.get('refresh_sha256'):
        require(args.refresh is not None and sha(args.refresh)==reference['refresh_sha256'],
                'Reference report requires its exact reviewed refresh metadata')
    bad_final=args.work/'incomplete-final.json'
    bad_final.write_text('{"final": true}\n')
    cases=[];outputs=[]
    for name,flags in [('normal',[]),('opt',['-O']),('oo',['-OO'])]:
        output=args.work/(name+'.html')
        common=['--repository',str(args.repository),'--evidence-root',str(args.evidence_root),
                '--built-at',reference['built_utc']]
        accepted_arguments=common+(['--refresh',str(args.refresh)]if args.refresh else[])
        tests=[('accepted',accepted_arguments+['--output',str(output)],True),
               ('help',['--help'],True),('unknown',['--unknown'],False),
               ('missing-evidence',['--repository',str(args.repository),'--evidence-root',str(args.work/'absent'),
                                    '--output',str(args.work/(name+'-missing.html'))],False),
               ('unfounded-final',common+['--output',str(args.work/(name+'-bad-final.html')),
                                         '--refresh',str(bad_final)],False)]
        for route,arguments,accepted in tests:
            command=['/usr/bin/python3',*flags,str(builder),*arguments]
            process=subprocess.run(command,capture_output=True,timeout=120)
            stdout=args.work/(name+'-'+route+'.stdout');stderr=args.work/(name+'-'+route+'.stderr')
            stdout.write_bytes(process.stdout);stderr.write_bytes(process.stderr)
            require((process.returncode==0)==accepted,'Wrong builder CLI outcome '+name+' '+route)
            cases.append({'case':name+'-'+route,'command':command,'returncode':process.returncode,
                          'stdout_sha256':sha(stdout),'stderr_sha256':sha(stderr)})
        outputs.append(output)
    require(len({sha(p)for p in outputs})==1,'Builder output changed under Python optimization')
    require(sha(outputs[0])==sha(args.reference_report),'Fixed-timestamp regeneration differs from reference')
    require(not any(p.name.endswith(('-missing.html','-bad-final.html'))for p in args.work.iterdir()),
            'Rejected route wrote an HTML report')
    receipt={'status':'PASS_ACTUAL_RENDERER_NORMAL_O_OO_IDENTICAL_HTML_AND_15_CLI_ROUTES',
             'builder_sha256':sha(builder),'test_source_sha256':sha(Path(__file__)),
             'html_sha256':sha(outputs[0]),'html_bytes':outputs[0].stat().st_size,
             'fixed_timestamp':reference['built_utc'],'cases':cases}
    (args.work/'RESULT.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({'status':receipt['status'],'html_sha256':receipt['html_sha256'],'cases':len(cases)}))


if __name__=='__main__':main()
