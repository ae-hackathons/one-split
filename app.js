const $=id=>document.getElementById(id), m=$('m'), d=$('d'), cut=$('cut')
let copy=false
function render(){
 const n=+m.value
 d.max=orders[n].length; cut.max=n-1
 const k=+d.value, p=+cut.value
 for(let el of [m,d,cut]) $(el.id+'v').textContent=el.value
 const rows=orders[n][k-1].slice()
 const total=rs=>{
  const seen=new Set()
  for(const row of rs) for(let j=1;j<n;j++){
   const a=row.slice(0,j)
   seen.add([...(a.includes('1')?a:row.slice(j))].sort().join(''))
  }
  return seen.size
 }
 const max=total(rows)
 if(copy)rows[k-1]=rows[0]
 $('copy').disabled=k===1
 $('copy').textContent=copy?'Restore best order':'Repeat first feature'
 document.querySelector('#board small').textContent=n+' examples / '+k+' feature'+(k===1?'':'s')
 $('result').textContent=total(rows)
 $('rows').innerHTML=rows.map(r=>'<div class="row">'+[...r].map((x,i)=>'<span class="cell '+(i<p?'on ':'')+(i===p-1?'space':'')+'">'+x+'</span>').join('')+'</div>').join('')
 $('foot').textContent='Best possible total for these settings: '+max
 $('why').textContent='There are '+k*(n-1)+' places to cut across '+k+' rows. At least '+(k*(n-1)-max)+' cuts repeat a split. Your current rows have '+(k*(n-1)-total(rows))+' repeats.'
}
for(let el of [m,d,cut]) el.oninput=()=>{if(el!==cut)copy=false;render()}
$('copy').onclick=()=>{copy=!copy;render()}
$('reset').onclick=()=>{m.value=8;render();d.value=5;cut.value=3;copy=false;render()}
render()
